module

public import Erdos361.UpperBound.Rows.Row1.SmallSaturatedPair
public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Rows.Row1.RampPairRanks
import Erdos361.UpperBound.Rows.Row1.TripleWidths
import Erdos361.UpperBound.Rows.T2.HalfPairLabels
import Erdos361.UpperBound.Rows.Row19.Strips
import Erdos361.UpperBound.General.SaturatedPair
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strips for the saturated half-pair rows of the middle replay -/

@[expose] public section

open Filter Topology OpenMathAgents
open scoped Pointwise

namespace Erdos361.Row1

open Shared

/-- Three strip endpoints, with a tighter initial endpoint at the prime order thirteen. -/
structure SaturatedTailBands (lo ell : ℝ) where
  first : ℝ
  firstThirteen : ℝ
  half : ℝ
  third : ℝ
  lo_ge : 27 / 1000 ≤ lo
  ell_ge : 9 / 16 ≤ ell
  lo_first : lo < first
  lo_firstThirteen : lo < firstThirteen
  first_half : first ≤ half
  firstThirteen_half : firstThirteen ≤ half
  half_third : half ≤ third
  third_top : third ≤ 79 / 280
  first_budget : 2 * first < 2 * ell - 1
  firstThirteen_budget : 2 * firstThirteen < 2 * ell - 1 ∨ 7 * firstThirteen < ell
  half_budget : half < 2 * ell - 1
  third_budget : 3 * third < ell ∨ third = half
  top_budget : 2 * (79 / 280) < ell
  scoreThirteen : (firstThirteen - lo) + 2 * (half - firstThirteen) + 3 * (third - half) +
    4 * (79 / 280 - third) ≤ 13 * (1 / 20)
  scoreLarge : ((first - lo) + 2 * (half - first)) / 17 +
    (3 / 13) * (third - half) + (1 / 3) * (79 / 280 - third) ≤ 1 / 20

private theorem thirds_rank {d R : ℕ} (hd : 9 ≤ d) (hr : 6 * R + 1 ≤ d + 6) :
    13 * R ≤ 3 * d := by
  by_cases h : 13 ≤ d
  · omega
  · omega

/-- The rank strips exclude a saturated pair at every admissible odd quotient order. -/
theorem profile_le_of_saturated_bands {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a lo ell : ℝ} {e : ℕ} [NeZero e] {b : ZMod e} {C : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : lo ≤ a) (hell : ell ≤ 1) (heodd : Odd e)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hb₀ : b ≠ 0)
    (hC₀ : 0 ∈ C) (hC : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (htail : ∀ r ∈ C, LabelTail U S e r (1 - ell))
    (D : SaturatedTailBands lo ell) : P (79 / 280) ≤ 1 / 20 := by
  classical
  have hnd : ¬ e ∣ 420 := by
    intro hd
    obtain ⟨n, hn, hbn⟩ := (h420.and hb).exists
    exact hb₀ (hbn.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hn)))
  have he₉ := odd_order_ge_nine heodd hnd
  by_cases heSmall : e = 9 ∨ e = 11
  · apply profile_le_of_small_saturated_pair hP h420 (D.lo_ge.trans ha) heSmall hb hb₀ hC₀ hC hmiss
    exact fun r hr => Row19.labelTail_mono (htail _ hr) (by linarith [D.ell_ge])
  let s : ℝ := 79 / 280
  have hs : 0 ≤ s := by norm_num [s]
  rcases le_or_gt a s with has | has
  · obtain ⟨μ, lam, hμ⟩ := exists_labelProfile U hs e
    let F := insert 0 (Finset.univ.filter fun r => 0 < μ r)
    let f (r : ZMod e) : ℝ := if r = 0 then lo else lam r
    let A (t : ℝ) := F.filter fun r => f r < t
    have hFpos (r : ZMod e) (hr : r ∈ F) (hr₀ : r ≠ 0) : 0 < μ r :=
      (Finset.mem_filter.mp ((Finset.mem_insert.mp hr).resolve_left hr₀)).2
    have hA₀ {t : ℝ} (ht : lo < t) : 0 ∈ A t :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, by simpa [f] using ht⟩
    have hF (r : ZMod e) (hr : r ∈ F) : lo ≤ f r := by
      by_cases hr₀ : r = 0
      · simp [f, hr₀]
      · simpa only [f, ite_eq_right hr₀] using ha.trans
          (labelPacking (NeZero.pos e) hP hs hμ (hFpos r hr hr₀)).2
    have hc (r : ZMod e) (hr : r ∈ F) : LabelCost U S e r (f r) := by
      by_cases hr₀ : r = 0
      · subst r
        refine ⟨fun _ => 0, Eventually.of_forall fun n => ⟨(S n).zero_mem, by simp⟩, ?_⟩
        intro ε hε
        have hf0 : 0 ≤ f 0 + ε := by simp only [f, ite_eq_left rfl]; linarith [D.lo_ge]
        exact Eventually.of_forall fun n => by simpa using mul_nonneg hf0 (Nat.cast_nonneg n)
      · simpa only [f, ite_eq_right hr₀] using labelCost_of_leastScale hP.le_atTop hμ (hFpos r hr hr₀)
    have hword {t H : ℝ} {k : ℕ} {T : Finset (ZMod e)} (hH : 0 ≤ H)
        (hk : (k : ℝ) * t + H < 1) (hT : ∀ r ∈ T, LabelTail U S e r H) :
        b ∉ sumFinset (Fin.snoc (fun _ : Fin k => A t) T) := by
      intro hm
      obtain ⟨g, hg, hsum⟩ := (mem_sumFinset_iff _ _).mp hm
      have hgL : g (Fin.last k) ∈ T := by simpa only [Fin.snoc_last] using hg (Fin.last k)
      have hgA (i : Fin k) : g i.castSucc ∈ A t := by simpa only [Fin.snoc_castSucc] using hg i.castSucc
      have hcost := labelCost_sum (fun i => hc _ (Finset.mem_filter.mp (hgA i)).1)
      have htarget := labelTail_add_labelCost hH (hT _ hgL) hcost
      rw [Fin.sum_univ_castSucc, add_comm] at hsum
      rw [hsum] at htarget
      have hsumle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
        (fun i _ => (Finset.mem_filter.mp (hgA i)).2.le)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsumle
      linarith [one_le_of_labelTail_target hP hb htarget]
    have hsum : ∑ r ∈ F, μ r = (e : ℝ) * P s := by
      rw [← sum_labelMass hP.toIsProfile hμ]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hr
      exact le_antisymm (le_of_not_gt (fun hp => hr (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hp⟩)))) (labelMass_nonneg hμ r)
    have hmass : (e : ℝ) * P s ≤ ∑ r ∈ F, (s - f r) := by
      rw [← hsum]
      apply Finset.sum_le_sum
      intro r hr
      by_cases hr₀ : r = 0
      · subst r
        simp only [f, ite_eq_left rfl]
        have hw := labelMass_le_width (NeZero.pos e) hP hs hμ 0
        rw [max_eq_right (sub_nonneg.mpr has)] at hw
        linarith
      · have hpack := (labelPacking (NeZero.pos e) hP hs hμ (hFpos _ hr hr₀)).1
        simp only [f, ite_eq_right hr₀]
        linarith
    have hFs : F = A s := by
      ext r
      constructor
      · intro hr
        refine Finset.mem_filter.mpr ⟨hr, ?_⟩
        by_cases hr₀ : r = 0
        · simpa [f, hr₀] using D.lo_first.trans_le
            (D.first_half.trans (D.half_third.trans D.third_top))
        · have hp := hFpos _ hr hr₀
          have hpack := (labelPacking (NeZero.pos e) hP hs hμ hp).1
          simp only [f, ite_eq_right hr₀]
          linarith
      · exact fun hr => (Finset.mem_filter.mp hr).1
    have hCC₀ : (0 : ZMod e) ∈ C + C := by simpa using Finset.add_mem_add hC₀ hC₀
    have hCC : e ≤ (C + C).card + 2 := by
      have h := T2.halfSupport_double_card hC₀ hC hmiss
      omega
    have hdouble (r : ZMod e) (hr : r ∈ C + C) : LabelTail U S e r (2 - 2 * ell) := by
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hr
      have h := T2.labelTail_add_labelTail hP.le_atTop (sub_nonneg.mpr hell)
        (sub_nonneg.mpr hell) (htail _ hx) (htail _ hy)
      rwa [show 1 - ell + (1 - ell) = 2 - 2 * ell by ring] at h
    have hhalf : (A D.half).card ≤ 2 := by
      have h := dense_tail_rank (k := 1) (Or.inl rfl) heodd
        (hA₀ (D.lo_first.trans_le D.first_half)) hCC₀ hCC h420 hb
        (hword (by linarith) (by norm_num; linarith [D.half_budget]) hdouble)
      simpa using h
    have hfirst : (A D.first).card ≤ 1 := by
      have h := dense_tail_rank (k := 2) (Or.inr rfl) heodd (hA₀ D.lo_first) hCC₀ hCC h420 hb
        (hword (by linarith) (by norm_num; linarith [D.first_budget]) hdouble)
      simpa using h
    obtain ⟨d₂, R₂, hdiv₂, hd₂, hc₂, hR₂⟩ := half_word_rank (k := 2) (by decide)
      (hA₀ (D.lo_first.trans_le (D.first_half.trans (D.half_third.trans D.third_top))))
      hC₀ hC h420 hb (hword (by linarith) (by norm_num; linarith [D.top_budget]) htail)
    rw [← hFs] at hc₂
    have hthird :
        (13 * (A D.third).card ≤ 3 * e) := by
      rcases D.third_budget with h | h
      · obtain ⟨d, R, _, hd, hc, hR⟩ := half_word_rank (k := 3) (by decide)
          (hA₀ (D.lo_first.trans_le (D.first_half.trans D.half_third))) hC₀ hC h420 hb
          (hword (by linarith) (by norm_num; linarith) htail)
        have hrank := thirds_rank hd (by omega : 6 * R + 1 ≤ d + 6)
        have hm := (Nat.mul_le_mul_left 13 hc).trans (by
          simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right e hrank)
        exact Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_assoc, Nat.mul_comm d e] using hm)
          (by omega : 0 < d)
      · rw [h]
        have he13 : 13 ≤ e := by
          have heOdd := Nat.odd_iff.mp heodd
          omega
        omega
    have hhalfR : ((A D.half).card : ℝ) ≤ 2 := by exact_mod_cast hhalf
    have hthirdR : (13 : ℝ) * (A D.third).card ≤ 3 * e := by exact_mod_cast hthird
    by_cases he13 : e = 13
    · subst e
      have hd₂' := ((Nat.dvd_prime (by decide : Nat.Prime 13)).mp hdiv₂).resolve_left (by omega)
      rw [hd₂'] at hc₂ hR₂
      have hF' : (F.card : ℝ) ≤ 4 := by
        have h := Nat.le_of_mul_le_mul_right hc₂ (by decide : 0 < (13 : ℕ))
        exact_mod_cast (show F.card ≤ 4 by omega)
      have hfirst13 : (A D.firstThirteen).card ≤ 1 := by
        rcases D.firstThirteen_budget with h | h
        · have hx := dense_tail_rank (k := 2) (Or.inr rfl) heodd (hA₀ D.lo_firstThirteen)
            hCC₀ hCC h420 hb (hword (by linarith) (by norm_num; linarith) hdouble)
          simpa using hx
        · obtain ⟨d, R, hd, hd9, hc, hr⟩ := half_word_rank (k := 7) (by decide)
            (hA₀ D.lo_firstThirteen) hC₀ hC h420 hb
            (hword (by linarith) (by norm_num; linarith) htail)
          have hd' := ((Nat.dvd_prime (by decide : Nat.Prime 13)).mp hd).resolve_left (by omega)
          subst d
          have hc' := Nat.le_of_mul_le_mul_right hc (by decide : 0 < (13 : ℕ))
          omega
      have hfirstR : ((A D.firstThirteen).card : ℝ) ≤ 1 := by exact_mod_cast hfirst13
      have hw := hmass.trans (width_sum_four D.third_top D.half_third
        D.firstThirteen_half le_rfl hF)
      change (13 : ℝ) * P s ≤ F.card * (s - D.third) +
        (A D.third).card * (D.third - D.half) +
        (A D.half).card * (D.half - D.firstThirteen) +
        (A D.firstThirteen).card * (D.firstThirteen - D.firstThirteen) +
        (A D.firstThirteen).card * (D.firstThirteen - lo) at hw
      have h₁ := mul_le_mul_of_nonneg_right hfirstR (sub_nonneg.mpr D.lo_firstThirteen.le)
      have h₂ := mul_le_mul_of_nonneg_right hhalfR (sub_nonneg.mpr D.firstThirteen_half)
      have h₃ := mul_le_mul_of_nonneg_right hthirdR (sub_nonneg.mpr D.half_third)
      have h₄ := mul_le_mul_of_nonneg_right hF' (sub_nonneg.mpr D.third_top)
      dsimp only [s] at hw
      norm_num at h₃
      linarith only [hw, h₁, h₂, h₃, h₄, D.scoreThirteen]
    · have he17 : 17 ≤ e := by
        have heOdd := Nat.odd_iff.mp heodd
        have h15 : e ≠ 15 := by
          rintro rfl
          exact hnd (by decide)
        omega
      have hF₂ : 3 * F.card ≤ e := by
        have hR : 3 * R₂ ≤ d₂ := by omega
        have hm := (Nat.mul_le_mul_left 3 hc₂).trans (by
          simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right e hR)
        exact Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_assoc, Nat.mul_comm d₂ e] using hm)
          (by omega : 0 < d₂)
      have heR : (17 : ℝ) ≤ e := by exact_mod_cast he17
      have hF₂R : (3 : ℝ) * F.card ≤ e := by exact_mod_cast hF₂
      have hfirstR : ((A D.first).card : ℝ) ≤ 1 := by exact_mod_cast hfirst
      have hw := hmass.trans (width_sum_four D.third_top D.half_third D.first_half le_rfl hF)
      change (e : ℝ) * P s ≤ F.card * (s - D.third) + (A D.third).card * (D.third - D.half) +
        (A D.half).card * (D.half - D.first) + (A D.first).card * (D.first - D.first) +
        (A D.first).card * (D.first - lo) at hw
      have h₁ := mul_le_mul_of_nonneg_right hfirstR (sub_nonneg.mpr D.lo_first.le)
      have h₂ := mul_le_mul_of_nonneg_right hhalfR (sub_nonneg.mpr D.first_half)
      have h₃ := mul_le_mul_of_nonneg_right hthirdR (sub_nonneg.mpr D.half_third)
      have h₄ := mul_le_mul_of_nonneg_right hF₂R (sub_nonneg.mpr D.third_top)
      have heR₀ : (0 : ℝ) ≤ e := by linarith only [heR]
      have hscaled := mul_le_mul_of_nonneg_right D.scoreLarge heR₀
      have hcost := mul_le_mul_of_nonneg_right heR
        (show 0 ≤ ((D.first - lo) + 2 * (D.half - D.first)) / 17 by
          linarith [D.lo_first, D.first_half])
      dsimp only [s] at hw
      have heP : (e : ℝ) * P s ≤ e * (1 / 20) := by
        change (e : ℝ) * P (79 / 280) ≤ _
        nlinarith only [hw, h₁, h₂, h₃, h₄, hscaled, hcost]
      exact le_of_mul_le_mul_left heP (by linarith)
  · change P s ≤ 1 / 20
    rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale s has.le]
    norm_num

/-- The saturated-band scores exclude an excess over half a period in a budgeted pair. -/
theorem windowMass_pair_le_half_of_bands {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a lo ell Y u v : ℝ} {y : ℕ → ℕ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (hex : 1 / 20 < P (79 / 280))
    (hy : IsActualPeriod U S y Y) (hu : 0 ≤ u) (huv : u ≤ v)
    (hbud : 2 * (u + v) ≤ 1 + Y) (ha : lo ≤ a) (hell : ell ≤ 1)
    (hheight : u + v - 3 * Y / 2 ≤ 1 - ell) (D : SaturatedTailBands lo ell) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
  by_contra! h
  obtain ⟨e, b, A, B, _, _, θ, _, he, heodd, _, hb₀, hA, hAB, hmiss, _, hC,
    _, _, hθ, hdata⟩ := saturatedWindowPair_profile hP
      (h420.mono fun n hn => even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hn))
      hy hu huv hbud (δ := windowMass P Y u + windowMass P Y v - Y / 2) (by ring) (by linarith)
  let _ : NeZero e := ⟨he.ne'⟩
  apply hex.not_ge (profile_le_of_saturated_bands hP h420 ha hell heodd
    (hdata.mono fun _ hn => hn.1) hb₀
    (by simpa using Finset.add_mem_add hA (hAB hA)) hC hmiss ?_ D)
  intro r hr
  have ht := labelTail_of_error (C := u + v - 3 * Y / 2) hP.le_atTop hθ
    (hdata.mono fun _ hn z hz hL => hn.2.2 z (by rwa [hz]) hL.le)
  exact Row19.labelTail_mono ht hheight

end Erdos361.Row1
