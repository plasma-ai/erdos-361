module

import all Erdos361.UpperBound.Rows.Row1.RampPair
import all Erdos361.UpperBound.Rows.Row1.FourWindows

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A15.DoubledRankCost
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row1.RampPairRanks
import Erdos361.UpperBound.Rows.T2.HalfPairLabels
import Erdos361.UpperBound.Rows.T3.PairRows
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Four windows at equality -/

@[expose] public section

open Filter OpenMathAgents
open scoped Pointwise

namespace Erdos361.Row1.FirstPlateau

open Shared T6 A15

private theorem profile_lt_of_pair_tails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {e : ℕ} [NeZero e] (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 59 / 1000 ≤ a) (has : a ≤ 79 / 280)
    {b : ZMod e} {C : Finset (ZMod e)} (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hC₀ : 0 ∈ C) (hC : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (htail : ∀ r ∈ C, LabelTail U S e r (1167 / 2800)) : P (79 / 280) < 1 / 20 := by
  classical
  have he := NeZero.pos e
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hunit : IsUnit ((1 : ℕ) : ZMod e) := by simp
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP (show (0 : ℝ) ≤ 79 / 280 by norm_num) he hunit
  let F := insert 0 E
  let f (r : ℕ) : ℝ := if r = 0 then 59 / 1000 else D.height r
  let A (t : ℝ) : Finset (ZMod e) := (F.filter fun r => f r ≤ t).image (Nat.cast : ℕ → ZMod e)
  have hzero : 0 ∉ E := by intro h; exact (Nat.lt_irrefl 0) (Finset.mem_Ioo.mp (hE h)).1
  have hmin (r : ℕ) (hr : r ∈ F) : 59 / 1000 ≤ f r := by
    by_cases h0 : r = 0
    · simp [f, h0]
    · simpa only [f, ite_eq_right h0] using
        ha.trans (first_height_ge_minimum D hP ((Finset.mem_insert.mp hr).resolve_left h0))
  have hmax (r : ℕ) (hr : r ∈ F) : f r ≤ 79 / 280 := by
    by_cases h0 : r = 0
    · norm_num [f, h0]
    · simpa only [f, ite_eq_right h0] using (D.height_mem r ((Finset.mem_insert.mp hr).resolve_left h0)).2
  have hAcard (t : ℝ) : (A t).card = (F.filter fun r => f r ≤ t).card := by
    apply Finset.card_image_of_injOn
    intro r hr q hq heq
    have hval (v : ℕ) (hv : v ∈ F) : v < e := by
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact he
      · exact (Finset.mem_Ioo.mp (hE hv)).2
    have hh := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt (hval r (Finset.mem_filter.mp hr).1),
      ZMod.val_natCast_of_lt (hval q (Finset.mem_filter.mp hq).1)] at hh
  have hA₀ {t : ℝ} (ht : 59 / 1000 ≤ t) : 0 ∈ A t := by
    refine Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, ?_⟩, Nat.cast_zero⟩
    simpa [f] using ht
  have hword {t H : ℝ} {k : ℕ} {T : Finset (ZMod e)} (ht : 0 ≤ t) (hH : 0 ≤ H)
      (hbudget : (k : ℝ) * t < 1 - H) (hT : ∀ r ∈ T, LabelTail U S e r H) :
      b ∉ sumFinset (Fin.snoc (fun _ : Fin k => A t) T) := by
    intro hw
    obtain ⟨g, hg, hsum⟩ := (mem_sumFinset_iff _ _).mp hw
    have hlast : g (Fin.last k) ∈ T := by simpa only [Fin.snoc_last] using hg (Fin.last k)
    have hprev (i : Fin k) : g i.castSucc ∈ A t := by simpa only [Fin.snoc_castSucc] using hg i.castSucc
    choose w hw hcast using fun i => Finset.mem_image.mp (hprev i)
    have hres : (∑ i, (w i : ZMod e)) + g (Fin.last k) = b := by
      rwa [Fin.sum_univ_castSucc, ← Finset.sum_congr rfl (fun i _ => hcast i)] at hsum
    have htail' : ProfileTail U S (↑(1 : ℕ) : ZMod e) (g (Fin.last k)) H := by
      intro ε hε
      exact (hT _ hlast ε hε).mono fun _ hn z hz => hn z (by simpa using hz)
    have hb' : ∀ᶠ n : ℕ in U, (↑(1 : ℕ) : ZMod e) * (n : ZMod e) = b := by simpa using hb
    have hlow := first_word_ge_of_tail_with_zero D hP hunit hH htail' hb' w
      (fun i => (Finset.mem_filter.mp (hw i)).1) hres
    have hhigh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) (fun i _ =>
      show (if w i = 0 then 0 else D.height (w i)) ≤ t by
        by_cases h0 : w i = 0
        · simpa [h0] using ht
        · simpa only [f, ite_eq_right h0] using (Finset.mem_filter.mp (hw i)).2)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hhigh
    linarith only [hlow, hhigh, hbudget]
  have hmass : (e : ℝ) * P (79 / 280) ≤ ∑ r ∈ F, (79 / 280 - f r) := by
    rw [D.total]
    apply Finset.sum_le_sum
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · have h := D.zero_mass
      rw [min_eq_left has] at h
      simp only [f, ite_eq_left rfl]
      linarith only [h, ha]
    · have hr₀ : r ≠ 0 := by
        intro h
        exact hzero (h ▸ hr)
      simpa only [f, ite_eq_right hr₀] using D.packing r hr
  have hcard_at_s : (A (79 / 280)).card = F.card := by
    rw [hAcard, Finset.filter_eq_self.mpr hmax]
  have hwidth := hmass.trans (width_le_four_strips hmin hmax)
  rw [← hAcard (83 / 1000), ← hAcard (166 / 1000), ← hAcard (194 / 1000), ← hcard_at_s] at hwidth
  have heodd : Odd e := ⟨C.card, by omega⟩
  have hb₀ : b ≠ 0 := fun hz => hmiss (by simpa [hz] using Finset.add_mem_add hC₀ hC₀)
  have hend (h : (e : ℝ) * P (79 / 280) < e * (1 / 20)) : P (79 / 280) < 1 / 20 :=
    lt_of_mul_lt_mul_left h he'.le
  -- Order nine is the only small order needing the supports themselves.
  by_cases he9 : e = 9
  · subst e
    obtain ⟨n, hn, hbn⟩ := (h420.and hb).exists
    have hb36 : b = 3 ∨ b = 6 := by
      have h3 : 3 ∣ b.val := by
        rw [← hbn, ZMod.val_natCast]
        exact (Nat.dvd_mod_iff (by decide : 3 ∣ 9)).mpr ((by decide : 3 ∣ 420).trans hn)
      have hbval₀ : b.val ≠ 0 := fun h => hb₀ (by rw [← ZMod.natCast_zmod_val b, h, Nat.cast_zero])
      have hbval₉ := ZMod.val_lt b
      have hbval : b.val = 3 ∨ b.val = 6 := by
        obtain ⟨k, hk⟩ := h3
        omega
      rcases hbval with h | h
      · left
        rw [← ZMod.natCast_zmod_val b, h, Nat.cast_ofNat]
      · right
        rw [← ZMod.natCast_zmod_val b, h, Nat.cast_ofNat]
    have havoid (k : ℕ) (hk : k = 1 ∨ k = 2) (r : ZMod 9) (hr : r ∈ A (79 / 280)) :
        b - k • r ∉ C := by
      intro hrC
      have hbudget : (k : ℝ) * (79 / 280) < 1 - (1167 / 2800) := by
        rcases hk with rfl | rfl <;> norm_num
      apply hword (k := k) (by norm_num) (by norm_num) hbudget htail
      refine (mem_sumFinset_iff _ _).mpr
        ⟨Fin.snoc (fun _ : Fin k => r) (b - k • r), ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [Fin.snoc_last] using hrC
        · simpa only [Fin.snoc_castSucc] using hr
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [add_comm, sub_add_cancel]
    have hrank : (A (79 / 280)).card ≤ 2 :=
      (Finset.card_le_card fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa only [one_nsmul, two_nsmul] using
          And.intro (havoid 1 (Or.inl rfl) r hr) (havoid 2 (Or.inr rfl) r hr)⟩).trans
        (order_nine_pair_rank b C hb36 hC₀ hC hmiss)
    have hfull : (F.card : ℝ) ≤ 2 := by exact_mod_cast (hcard_at_s ▸ hrank)
    have hs := hmass.trans (Finset.sum_le_sum fun r hr =>
      show 79 / 280 - f r ≤ 79 / 280 - 59 / 1000 by linarith only [hmin r hr])
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    apply hend
    norm_num at hs ⊢
    linarith only [hs, hfull]
  -- A doubled tail has at least `e - 2` labels, so the first two strips are sparse.
  have hCC₀ : (0 : ZMod e) ∈ C + C := by simpa using Finset.add_mem_add hC₀ hC₀
  have hCC : e ≤ (C + C).card + 2 := by
    have h := T2.halfSupport_double_card hC₀ hC hmiss
    omega
  have hdouble (r : ZMod e) (hr : r ∈ C + C) : LabelTail U S e r (1167 / 1400) := by
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hr
    have h := T2.labelTail_add_labelTail hP.le_atTop (by norm_num) (by norm_num) (htail x hx) (htail y hy)
    rwa [show (1167 / 2800 : ℝ) + 1167 / 2800 = 1167 / 1400 by norm_num] at h
  have h₁ : (A (83 / 1000)).card ≤ 1 := by
    have h := dense_tail_rank (k := 2) (Or.inr rfl) heodd (hA₀ (t := 83 / 1000) (by norm_num)) hCC₀ hCC h420 hb
      (hword (by norm_num) (by norm_num) (by norm_num) hdouble)
    simpa using h
  have h₂ : (A (166 / 1000)).card ≤ 2 := by
    have h := dense_tail_rank (k := 1) (Or.inl rfl) heodd (hA₀ (t := 166 / 1000) (by norm_num)) hCC₀ hCC h420 hb
      (hword (by norm_num) (by norm_num) (by norm_num) hdouble)
    simpa using h
  obtain ⟨d₃, R₃, hd₃, hd₃₉, hproj₃, hR₃⟩ := half_word_rank (k := 3) (by decide)
    (hA₀ (t := 194 / 1000) (by norm_num)) hC₀ hC h420 hb
    (hword (by norm_num) (by norm_num) (by norm_num) htail)
  obtain ⟨d₂, R₂, hd₂, hd₂₉, hproj₂, hR₂⟩ := half_word_rank (k := 2) (by decide)
    (hA₀ (t := 79 / 280) (by norm_num)) hC₀ hC h420 hb
    (hword (by norm_num) (by norm_num) (by norm_num) htail)
  norm_num at hR₃ hR₂
  have hn₁ : ((A (83 / 1000)).card : ℝ) ≤ 1 := by exact_mod_cast h₁
  have hn₂ : ((A (166 / 1000)).card : ℝ) ≤ 2 := by exact_mod_cast h₂
  apply hend
  by_cases he17 : 17 ≤ e
  · have hrank₃ : 27 * (A (194 / 1000)).card ≤ 7 * e := by
      have h := Nat.mul_le_mul_left 27 hproj₃
      have h' := Nat.mul_le_mul_right e (show 27 * R₃ ≤ 7 * d₃ by omega)
      simp only [← Nat.mul_assoc] at h
      have hmul : (27 * (A (194 / 1000)).card) * d₃ ≤ (7 * e) * d₃ := by
        calc
          _ ≤ (7 * d₃) * e := h.trans h'
          _ = _ := by ac_rfl
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    have hrank₂ : 3 * (A (79 / 280)).card ≤ e := by
      have h := Nat.mul_le_mul_left 3 hproj₂
      have h' := Nat.mul_le_mul_right e (show 3 * R₂ ≤ d₂ by omega)
      simp only [← Nat.mul_assoc] at h
      exact Nat.le_of_mul_le_mul_right (h.trans (by simpa only [Nat.mul_comm d₂ e] using h')) (by omega)
    have hc₃ : (27 : ℝ) * (A (194 / 1000)).card ≤ 7 * e := by exact_mod_cast hrank₃
    have hc₂ : (3 : ℝ) * (A (79 / 280)).card ≤ e := by exact_mod_cast hrank₂
    have he17' : (17 : ℝ) ≤ e := by exact_mod_cast he17
    linarith only [hwidth, hn₁, hn₂, hc₃, hc₂, he17']
  have he_missing : ¬ e ∣ 420 := fun h => by
    obtain ⟨n, hn, hbn⟩ := (h420.and hb).exists
    have hz := (ZMod.natCast_eq_zero_iff n e).mpr (h.trans hn)
    exact hb₀ (hbn.symm.trans hz)
  have heSmall : e = 11 ∨ e = 13 := by
    have he₉ := odd_order_ge_nine heodd he_missing
    have hecases : e = 11 ∨ e = 13 ∨ e = 15 := by
      obtain ⟨k, hk⟩ := heodd
      omega
    rcases hecases with h₁₁ | h₁₃ | h₁₅
    · exact Or.inl h₁₁
    · exact Or.inr h₁₃
    · exfalso
      apply he_missing
      rw [h₁₅]
      decide
  have hd_full {d : ℕ} (hd : d ∣ e) (hd₉ : 9 ≤ d) : d = e := by
    have hp : Nat.Prime e := by rcases heSmall with rfl | rfl <;> decide
    exact ((Nat.dvd_prime hp).mp hd).resolve_left (by omega)
  rw [hd_full hd₂ hd₂₉] at hproj₂ hR₂
  rw [hd_full hd₃ hd₃₉] at hproj₃ hR₃
  have hc₃ := Nat.le_of_mul_le_mul_right hproj₃ he
  have hc₂ := Nat.le_of_mul_le_mul_right hproj₂ he
  have hr₃ : ((A (194 / 1000)).card : ℝ) ≤ (R₃ : ℝ) := by exact_mod_cast hc₃
  have hr₂ : ((A (79 / 280)).card : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast hc₂
  rcases heSmall with rfl | rfl
  · have h₃ : (R₃ : ℝ) ≤ 2 := by exact_mod_cast (show R₃ ≤ 2 by omega)
    have h₂' : (R₂ : ℝ) ≤ 3 := by exact_mod_cast (show R₂ ≤ 3 by omega)
    norm_num at hwidth ⊢
    linarith only [hwidth, hn₁, hn₂, hr₃, hr₂, h₃, h₂']
  · have h₃ : (R₃ : ℝ) ≤ 3 := by exact_mod_cast (show R₃ ≤ 3 by omega)
    have h₂' : (R₂ : ℝ) ≤ 4 := by exact_mod_cast (show R₂ ≤ 4 by omega)
    norm_num at hwidth ⊢
    linarith only [hwidth, hn₁, hn₂, hr₃, hr₂, h₃, h₂']

/-- At the least period in the middle range, the two last windows cost at most half a period. -/
theorem ramp_pair_le_half {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 59 / 1000 ≤ a) (ha' : a ≤ 33 / 400) (hex : 1 / 20 ≤ P (79 / 280)) :
    windowMass P a (79 / 280) + windowMass P a (79 / 280 - a) ≤ a / 2 := by
  by_contra! h
  have hy := leastPositive_actualPeriod hP (by linarith only [ha])
  obtain ⟨e, _, b, C, θ, _, _, _, _, _, hb, hC₀, hC, hmiss, hθ, htail, _⟩ :=
    T3.pairExcess_rows (d := 420) (s := 79 / 280) (c₀ := 1167 / 2800)
      (u := 79 / 280 - a) (v := 79 / 280) hP h420 (by decide) hy
      (by linarith only [ha']) (by linarith only [ha]) (by linarith only [ha]) (by linarith only [ha])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [ha']) (by linarith only [h])
  let _ : NeZero e := ⟨by omega⟩
  apply hex.not_gt (profile_lt_of_pair_tails hP h420 ha (by linarith only [ha']) hb hC₀ hC hmiss ?_)
  intro r hr
  exact labelTail_of_error hP.le_atTop hθ (htail.mono fun _ hn z hz hlt => hn z (by rwa [hz]) hlt.le)

theorem four_windows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (haLo : 59 / 1000 ≤ a) (haHi : a ≤ 9 / 140) (hex : 1 / 20 ≤ P (79 / 280)) : False := by
  have h420 : ∀ᶠ n in U, 420 ∣ n := hS.mono fun _ h => h.1
  have hpair := ramp_pair_le_half hP h420 haLo (by linarith only [haHi]) hex
  unfold windowMass at hpair
  rw [show (79 / 280 : ℝ) - a - a = 79 / 280 - 2 * a by ring] at hpair
  have ha : 0 < a := by linarith only [haLo]
  have h₆ := short_power_comparison (h := 6) (t := 79 / 280 - 2 * a) hP h420 ha
    (by linarith only [haHi]) (Or.inl rfl) (by norm_num; linarith only [haLo])
  norm_num at h₆
  rcases h₆ with h₆ | h₆
  swap
  · linarith only [hpair, h₆, hex, haLo, haHi]
  unfold windowMass at h₆
  rw [show (79 / 280 : ℝ) - 2 * a - a = 79 / 280 - 3 * a by ring] at h₆
  have h₁₀ := short_power_comparison (h := 10) (t := 79 / 280 - 3 * a) hP h420 ha
    (by linarith only [haHi]) (Or.inr rfl) (by norm_num; linarith only [haLo])
  norm_num at h₁₀
  rcases h₁₀ with h₁₀ | h₁₀
  · unfold windowMass at h₁₀
    have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (79 / 280 - 3 * a - a)
      (by linarith only [haLo])
    rw [hzero, sub_zero] at h₁₀
    linarith only [hpair, h₆, h₁₀, hex, haHi]
  · linarith only [hpair, h₆, h₁₀, hex, haLo, haHi]

end Erdos361.Row1.FirstPlateau
