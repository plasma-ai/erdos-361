module

public import Erdos361.UpperBound.Rows.Row1.HalfPair
public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row1.RampPairRanks
import Erdos361.UpperBound.Rows.Row1.TripleWidths
import Erdos361.UpperBound.Rows.Row19.Strips
import Erdos361.UpperBound.Rows.T2.HalfPairLabels
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Physical saturated-pair bounds at orders nine and eleven -/

@[expose] public section

open Filter OpenMathAgents
open scoped Pointwise

namespace Erdos361.Row1

open Shared

private theorem orderNine_repetition :
    ∀ p q r b x : ZMod 9, let C : Finset (ZMod 9) := {0, p, q, r}
      C.card = 4 → (b = 3 ∨ b = 6) → b ∉ C + C → x ≠ 0 →
      ∃ h : Fin 6, 0 < h.val ∧ b - h.val • x ∈ C := by decide +kernel

/-- The two smallest odd exceptional orders are excluded by uniform tail widths. -/
theorem profile_le_of_small_saturated_pair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {e : ℕ} [NeZero e] {b : ZMod e} {C : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 27 / 1000 ≤ a)
    (he : e = 9 ∨ e = 11) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hb₀ : b ≠ 0) (hC₀ : 0 ∈ C) (hC : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (htail : ∀ r ∈ C, LabelTail U S e r (7 / 16)) : P (79 / 280) ≤ 1 / 20 := by
  classical
  let s : ℝ := 79 / 280
  let L : ℝ := 27 / 1000
  have hs : 0 ≤ s := by norm_num [s]
  obtain ⟨μ, lam, hPμ⟩ := exists_labelProfile U hs e
  let F := insert 0 (Finset.univ.filter fun r => 0 < μ r)
  let f (r : ZMod e) : ℝ := if r = 0 then L else lam r
  let A (t : ℝ) := F.filter fun r => f r < t
  have hFpos (r : ZMod e) (hr : r ∈ F) (hr₀ : r ≠ 0) : 0 < μ r :=
    (Finset.mem_filter.mp ((Finset.mem_insert.mp hr).resolve_left hr₀)).2
  have hA₀ {t : ℝ} (ht : L < t) : 0 ∈ A t :=
    Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, by simpa [f] using ht⟩
  have hmin (r : ZMod e) (hr : r ∈ F) : L ≤ f r := by
    by_cases hr₀ : r = 0
    · simp [f, hr₀]
    · simpa only [f, ite_eq_right hr₀] using ha.trans (labelPacking (NeZero.pos e) hP hs hPμ
        (hFpos _ hr hr₀)).2
  have hcost (r : ZMod e) (hr : r ∈ F) : LabelCost U S e r (f r) := by
    by_cases h : r = 0
    · subst r
      refine ⟨fun _ => 0, Eventually.of_forall fun n => ⟨(S n).zero_mem, by simp⟩, ?_⟩
      intro ε hε
      have hL : 0 ≤ f 0 + ε := by simp only [f, ite_eq_left rfl]; dsimp [L]; linarith
      exact Eventually.of_forall fun n => by simpa using mul_nonneg hL (Nat.cast_nonneg n)
    · simpa only [f, ite_eq_right h] using labelCost_of_leastScale hP.le_atTop hPμ (hFpos _ hr h)
  have hword {t : ℝ} {k : ℕ} (hk : (k : ℝ) * t + 7 / 16 < 1) :
      b ∉ sumFinset (Fin.snoc (fun _ : Fin k => A t) C) := by
    intro hm
    obtain ⟨g, hg, hsum⟩ := (mem_sumFinset_iff _ _).mp hm
    have hlast : g (Fin.last k) ∈ C := by simpa only [Fin.snoc_last] using hg (Fin.last k)
    have hslots (i : Fin k) : g i.castSucc ∈ A t := by simpa only [Fin.snoc_castSucc] using hg i.castSucc
    have hc := labelCost_sum (fun i => hcost _ (Finset.mem_filter.mp (hslots i)).1)
    have htarget := labelTail_add_labelCost (by norm_num) (htail _ hlast) hc
    rw [Fin.sum_univ_castSucc, add_comm] at hsum
    rw [hsum] at htarget
    have heq := one_le_of_labelTail_target hP hb htarget
    have hsumle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
      (fun i _ => (Finset.mem_filter.mp (hslots i)).2.le)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsumle
    linarith
  have haS : a ≤ s ∨ P s = 0 := by
    rcases le_total a s with h | h
    · exact Or.inl h
    · exact Or.inr (profileZeroBelowScale U S P a hP.toIsProfile hP.scale s h)
  rcases haS with haS | hz
  · have hsumF : ∑ r ∈ F, μ r = (e : ℝ) * P s := by
      rw [← sum_labelMass hP.toIsProfile hPμ]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hr
      exact le_antisymm (le_of_not_gt (fun hp => hr (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)))) (labelMass_nonneg hPμ r)
    have hmass : (e : ℝ) * P s ≤ ∑ r ∈ F, (s - f r) := by
      rw [← hsumF]
      apply Finset.sum_le_sum
      intro r hr
      by_cases h : r = 0
      · subst r
        simp only [f, ite_eq_left rfl]
        have hw := labelMass_le_width (NeZero.pos e) hP hs hPμ 0
        rw [max_eq_right (sub_nonneg.mpr haS)] at hw
        exact hw.trans (sub_le_sub_left (show L ≤ a from ha) s)
      · have hw := (labelPacking (NeZero.pos e) hP hs hPμ (hFpos _ hr h)).1
        simp only [f, ite_eq_right h]
        linarith
    rcases he with rfl | rfl
    · have hbt : b = 3 ∨ b = 6 := by
        obtain ⟨n, hn, hbn⟩ := (h420.and hb).exists
        have hn₃ := Nat.mod_eq_zero_of_dvd ((by decide : 3 ∣ 420).trans hn)
        have hres := congrArg ZMod.val hbn
        rw [ZMod.val_natCast] at hres
        have hbmod : b.val % 3 = 0 := by
          rw [← hres, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9), hn₃]
        have hbpos : 0 < b.val := Nat.pos_of_ne_zero fun h => hb₀ ((ZMod.val_eq_zero b).mp h)
        have hblt := b.val_lt
        rcases (show b.val = 3 ∨ b.val = 6 by omega) with h | h
        · exact Or.inl ((ZMod.natCast_zmod_val b).symm.trans
            (congrArg (fun m : ℕ => (m : ZMod 9)) h))
        · exact Or.inr ((ZMod.natCast_zmod_val b).symm.trans
            (congrArg (fun m : ℕ => (m : ZMod 9)) h))
      have havoid (k : ℕ) (hk : k = 1 ∨ k = 2) (r : ZMod 9) (hr : r ∈ A (7 / 25)) :
          b - k • r ∉ C := by
        intro hc
        have hbud : k * (7 / 25 : ℝ) + 7 / 16 < 1 := by rcases hk with rfl | rfl <;> norm_num
        apply hword hbud
        refine (mem_sumFinset_iff _ _).mpr ⟨Fin.snoc (fun _ : Fin k => r) (b - k • r), ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa only [Fin.snoc_last] using hc
          · simpa only [Fin.snoc_castSucc] using hr
        · rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          rw [add_comm, sub_add_cancel]
      have hAcard : (A (7 / 25)).card ≤ 2 :=
        (Finset.card_le_card fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa only [one_nsmul, two_nsmul] using
            And.intro (havoid 1 (Or.inl rfl) r hr) (havoid 2 (Or.inr rfl) r hr)⟩).trans
          (order_nine_pair_rank b C hbt hC₀ hC hmiss)
      have hA0 : (0 : ZMod 9) ∈ A (7 / 25) := hA₀ (by norm_num [L])
      have hcount : ((A (7 / 25)).erase 0).card ≤ 1 := by
        have := Finset.card_erase_add_one hA0
        omega
      have hC' := Finset.card_erase_add_one hC₀
      obtain ⟨p, q, r, _, _, _, hshape⟩ := Finset.card_eq_three.mp (by omega : (C.erase 0).card = 3)
      have hshape' : C = {0, p, q, r} := by rw [← Finset.insert_erase hC₀, hshape]
      have hnonzero (x : ZMod 9) (hx : x ∈ F) (hne : x ≠ 0) : (9 / 80 : ℝ) ≤ f x := by
        obtain ⟨h, hpos, hh⟩ := orderNine_repetition p q r b x
          (by rw [← hshape']; omega) hbt (by rwa [← hshape']) hne
        rw [← hshape'] at hh
        have hrow := labelLeastRow (k := h.val) hP hPμ hb (hFpos _ hx hne)
          (by norm_num) (htail _ hh)
        have hh' : (h.val : ℝ) ≤ 5 := by exact_mod_cast (show h.val ≤ 5 by omega)
        have hpos' : (0 : ℝ) ≤ lam x := (by norm_num [L] : (0 : ℝ) ≤ L).trans
          (by simpa [f, hne] using hmin x hx)
        have hmul := mul_le_mul_of_nonneg_right hh' hpos'
        simp only [f, ite_eq_right hne]
        linarith
      have hF0 : (0 : ZMod 9) ∈ F := Finset.mem_insert_self _ _
      rw [← Finset.add_sum_erase _ _ hF0] at hmass
      have hsum : ∑ x ∈ F.erase 0, (s - f x) ≤
          ((A (7 / 25)).erase 0).card * (7 / 25 - 9 / 80) + (F.erase 0).card * (s - 7 / 25) := by
        have hEq : (F.erase 0).filter (fun r => f r < 7 / 25) = (A (7 / 25)).erase 0 := by
          ext x
          simp [A, and_assoc]
        calc
          _ ≤ ∑ x ∈ F.erase 0, ((if f x < 7 / 25 then 7 / 25 - 9 / 80 else 0) + (s - 7 / 25)) := by
            apply Finset.sum_le_sum
            intro x hx
            have := hnonzero _ (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)
            split_ifs <;> linarith
          _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_filter, hEq]
            simp only [Finset.sum_const, nsmul_eq_mul]
      have hcard : (F.erase 0).card ≤ 8 := by
        have h := Finset.card_le_univ F
        rw [ZMod.card] at h
        have := Finset.card_erase_add_one hF0
        omega
      have hcntR : (((A (7 / 25)).erase 0).card : ℝ) ≤ 1 := by exact_mod_cast hcount
      have hcardR : ((F.erase 0).card : ℝ) ≤ 8 := by exact_mod_cast hcard
      norm_num [f, L, s] at hmass hsum ⊢
      linarith only [hmass, hsum, hcntR, hcardR]
    · have heodd : Odd 11 := by decide
      have hRank (k : ℕ) (hk : 0 < k) {t : ℝ} (ht : L < t) (hbud : k * t + 7 / 16 < 1) :
          ∃ R, (A t).card ≤ R ∧ 2 * k * R + 1 ≤ 11 + 2 * k := by
        obtain ⟨d, R, hd, hd9, hproj, hrank⟩ :=
          half_word_rank hk (hA₀ ht) hC₀ hC h420 hb (hword hbud)
        have hd' := ((Nat.dvd_prime (by decide : Nat.Prime 11)).mp hd).resolve_left (by omega)
        subst d
        exact ⟨R, Nat.le_of_mul_le_mul_right hproj (by decide), hrank⟩
      obtain ⟨r₁, hr₁, hr₁'⟩ := hRank 6 (by decide) (t := 93 / 1000) (by norm_num [L]) (by norm_num)
      obtain ⟨r₂, hr₂, hr₂'⟩ := hRank 3 (by decide) (t := 187 / 1000) (by norm_num [L]) (by norm_num)
      obtain ⟨r₃, hr₃, hr₃'⟩ := hRank 2 (by decide) (t := 281 / 1000) (by norm_num [L]) (by norm_num)
      -- Every positive-mass label begins strictly before the cutoff.
      have hFs : F = A s := by
        ext r
        constructor
        · intro hr
          apply Finset.mem_filter.mpr
          refine ⟨hr, ?_⟩
          by_cases hr₀ : r = 0
          · norm_num [f, hr₀, L, s]
          · have hp := hFpos _ hr hr₀
            have hw := (labelPacking (by decide : 0 < (11 : ℕ)) hP hs hPμ hp).1
            simp only [f, ite_eq_right hr₀]
            linarith
        · intro hr
          exact (Finset.mem_filter.mp hr).1
      obtain ⟨r₄, hr₄, hr₄'⟩ := hRank 1 (by decide) (t := s) (by norm_num [L, s]) (by norm_num [s])
      rw [← hFs] at hr₄
      have h₁ : ((A (93 / 1000)).card : ℝ) ≤ 1 := by
        exact_mod_cast (show (A (93 / 1000)).card ≤ 1 by omega)
      have h₂ : ((A (187 / 1000)).card : ℝ) ≤ 2 := by
        exact_mod_cast (show (A (187 / 1000)).card ≤ 2 by omega)
      have h₃ : ((A (281 / 1000)).card : ℝ) ≤ 3 := by
        exact_mod_cast (show (A (281 / 1000)).card ≤ 3 by omega)
      have h₄ : (F.card : ℝ) ≤ 6 := by exact_mod_cast (show F.card ≤ 6 by omega)
      have hw := hmass.trans (width_sum_four (t₁ := 281 / 1000) (t₂ := 187 / 1000)
        (t₃ := 93 / 1000) (t₄ := 93 / 1000) (by norm_num [s]) (by norm_num) (by norm_num) le_rfl hmin)
      change (11 : ℝ) * P s ≤ F.card * (s - 281 / 1000) +
        (A (281 / 1000)).card * (281 / 1000 - 187 / 1000) +
        (A (187 / 1000)).card * (187 / 1000 - 93 / 1000) +
        (A (93 / 1000)).card * (93 / 1000 - 93 / 1000) +
        (A (93 / 1000)).card * (93 / 1000 - L) at hw
      norm_num [s, L] at hw ⊢
      linarith only [hw, h₁, h₂, h₃, h₄]
  · change P s ≤ 1 / 20
    rw [hz]
    norm_num

/-- The stronger half-pair comparison used by the ten selected middle rows. -/
theorem windowMass_stronger_half {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hex : 1 / 20 < P (79 / 280)) (ha : 363 / 10000 ≤ a) (ha' : a ≤ 1 / 20) :
    windowMass P a (79 / 280) + windowMass P a (79 / 280 - 2 * a) ≤ (7 / 13) * a := by
  by_contra! h
  let u : ℝ := 79 / 280 - 2 * a
  let v : ℝ := 79 / 280
  let δ := windowMass P a u + windowMass P a v - a / 2
  have hδ : a / 26 < δ := by dsimp [δ, u, v]; linarith
  have hδ₀ : 0 < δ := by linarith
  have hy := leastPositive_actualPeriod hP (by linarith)
  obtain ⟨e, b, A, B, _, _, θ, _, he, hodd, hcap, hb₀, hA, hAB, hmiss, _, hcard,
    _, _, hθ, hdata⟩ := saturatedWindowPair_profile hP
      (h420.mono fun n hn => even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hn)) hy
      (u := u) (v := v) (by dsimp [u]; linarith) (by dsimp [u, v]; linarith)
      (by dsimp [u, v]; linarith) (δ := δ) (by dsimp [δ]; ring) hδ₀
  have hnd : ¬ e ∣ 420 := by
    obtain ⟨n, hn, _, hs, _⟩ := (h420.and hdata).exists
    exact fun hd => hs.targetNotDvd (hd.trans hn)
  have he₉ := odd_order_ge_nine hodd hnd
  have he' : (e : ℝ) < 13 := hcap.trans_lt ((div_lt_iff₀ (by positivity : 0 < 2 * δ)).mpr (by linarith))
  have he₁₃ : e < 13 := by exact_mod_cast he'
  have hodd₂ := Nat.odd_iff.mp hodd
  have hcases : e = 9 ∨ e = 11 := by omega
  let _ : NeZero e := ⟨he.ne'⟩
  apply hex.not_ge (profile_le_of_small_saturated_pair hP h420 (by linarith) hcases
    (hdata.mono fun _ hn => hn.1) hb₀
    (by simpa using Finset.add_mem_add hA (hAB hA)) hcard hmiss ?_)
  intro r hr
  have ht := labelTail_of_error (C := u + v - 3 * a / 2) hP.le_atTop hθ
    (hdata.mono fun n hn z hz hL => hn.2.2 z (by rwa [hz]) hL.le)
  exact Row19.labelTail_mono ht (by dsimp [u, v]; linarith)

end Erdos361.Row1
