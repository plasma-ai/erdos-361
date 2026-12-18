module

public import Erdos361.Certificates.Row2Dual.Checker
public import Erdos361.UpperBound.Rows.Row20.Joint.Cover
public import Erdos361.UpperBound.Rows.Row2.Basic

import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T6.ShiftedStrip
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Packing, nesting and paired windows for the dual certificates -/

@[expose] public section

namespace Erdos361.Row2.Dual

open Filter Erdos361.Certificates Erdos361.Row20.Joint

private theorem position_interpolate {c : Cell} {a : ℝ} (hlo : (c.aLo.val : ℝ) ≤ a)
    (hhi : a ≤ (c.aHi.val : ℝ)) :
    (1 - c.position a) * (c.aLo.val : ℝ) + c.position a * (c.aHi.val : ℝ) = a := by
  by_cases hzero : (c.aHi.val : ℝ) - c.aLo.val = 0
  · have heq : (c.aLo.val : ℝ) = a := by linarith
    simp [Cell.position, heq]
  · have h := div_mul_cancel₀ (a - c.aLo.val : ℝ) hzero
    change c.position a * ((c.aHi.val : ℝ) - c.aLo.val) = a - c.aLo.val at h
    linear_combination h

private theorem window_packing {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (ha : 0 ≤ a) (t : ℝ) :
    windowMass P a t ≤ max 0 (t - a) := by
  have hzero := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  by_cases h : a ≤ t
  · have hPnonneg := Shared.profile_monotone hP.toIsProfile (sub_nonneg.mpr h)
    rw [Shared.profile_of_nonpos hP.toIsProfile le_rfl] at hPnonneg
    have hstrip := Shared.profile_sub_le hP.toIsProfile h
    rw [hzero a le_rfl, sub_zero] at hstrip
    unfold windowMass
    linarith [le_max_right 0 (t - a)]
  · unfold windowMass
    have hta : t ≤ a := le_of_not_ge h
    rw [hzero t hta, hzero (t - a) ((sub_le_self t ha).trans hta), sub_self]
    exact le_max_left _ _

private theorem sum_single_count (m : ℕ → ℝ) (n j : ℕ) :
    (∑ i ∈ Finset.range n, ([j].count i : ℝ) * m i) =
      if j < n then m j else 0 := by
  simp_rw [show ∀ i : ℕ, ([j].count i : ℝ) * m i = if i = j then m j else 0 by
    intro i
    by_cases h : i = j
    · subst i
      simp
    · simp [h, Ne.symm h]]
  simp [Finset.sum_ite_eq', Finset.mem_range]

private theorem sum_pair_count (m : ℕ → ℝ) (n i j : ℕ) :
    (∑ k ∈ Finset.range n, ([i, j].count k : ℝ) * m k) =
      (if i < n then m i else 0) + (if j < n then m j else 0) := by
  rw [show [i, j] = [i] ++ [j] by rfl]
  simp only [List.count_append, Nat.cast_add, add_mul, Finset.sum_add_distrib, sum_single_count]

/-- Packing and nesting apply at any cutoff bounded by the checked sampling cutoff. -/
theorem elementaryRow_sound_at {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a)
    {sampled : NQ} (hs : s ≤ (sampled.val : ℝ)) {c : Cell}
    (hlo : (c.aLo.val : ℝ) ≤ a) (hhi : a ≤ (c.aHi.val : ℝ)) {r : Row}
    (hr : elementaryRowOKAt sampled c r = true) :
    ∑ i ∈ Finset.range c.bins, coeff r i * windowMass P a (s - (i : ℝ) * a) ≤
      cost (c.position a) r := by
  have hpos := Cell.position_mem hlo hhi
  have hnonneg (b : NQ) : 0 ≤ (b.val : ℝ) := by exact_mod_cast NQ.val_nonneg b
  let m (i : ℕ) := windowMass P a (s - (i : ℝ) * a)
  change ∑ i ∈ Finset.range c.bins, coeff r i * m i ≤ cost (c.position a) r
  have hcost : 0 ≤ cost (c.position a) r :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hpos.2) (hnonneg _)) (mul_nonneg hpos.1 (hnonneg _))
  have hmass (i : ℕ) : 0 ≤ m i :=
    sub_nonneg.mpr (Shared.profile_monotone hP.toIsProfile (sub_le_self _ ha.le))
  unfold elementaryRowOKAt at hr
  split at hr
  · rename_i i hposList hnegList
    obtain ⟨hpl, hpr⟩ := Bool.and_eq_true_iff.mp hr
    have hval {b d : NQ} (h : NQ.le (NQ.tsub sampled (NQ.nsmul (i + 1) b)) d = true) :
        max (s - ((i : ℝ) + 1) * (b.val : ℝ)) 0 ≤ d.val := by
      apply (max_le_max (sub_le_sub_right hs _) le_rfl).trans
      simpa only [NQ.val_tsub, NQ.val_nsmul, Rat.cast_max, Rat.cast_sub, Rat.cast_mul,
        Rat.cast_add, Rat.cast_natCast, Nat.cast_add, Nat.cast_one, Rat.cast_one, Rat.cast_zero]
        using cast_le h
    have hs₀ := hval hpl
    have hs₁ := hval hpr
    have h₀ := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hs₀) (sub_nonneg.mpr hpos.2)
    have h₁ := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hs₁) hpos.1
    have hinterp := position_interpolate hlo hhi
    have hbound : s - ((i : ℝ) + 1) * a ≤ cost (c.position a) r :=
      calc
        _ = s - ((i : ℝ) + 1) *
            ((1 - c.position a) * (c.aLo.val : ℝ) + c.position a * (c.aHi.val : ℝ)) :=
              congrArg (fun x => s - ((i : ℝ) + 1) * x) hinterp.symm
        _ = (1 - c.position a) * (s - ((i : ℝ) + 1) * (c.aLo.val : ℝ)) +
            c.position a * (s - ((i : ℝ) + 1) * (c.aHi.val : ℝ)) := by ring
        _ ≤ _ := add_le_add h₀ h₁
    have hpack := window_packing hP ha.le (s - (i : ℝ) * a)
    rw [show s - (i : ℝ) * a - a = s - ((i : ℝ) + 1) * a by ring] at hpack
    simp only [coeff, hposList, hnegList, List.count_nil, Nat.cast_zero, sub_zero, sum_single_count]
    split
    · exact hpack.trans (max_le hcost hbound)
    · exact hcost
  · rename_i j i hposList hnegList
    have hij : i ≤ j := of_decide_eq_true hr
    have hmono := (Shared.windowMassBounds U S P _ a hP.toIsProfile
      (leastPositive_actualPeriod hP ha)).1
    have ht : s - (j : ℝ) * a ≤ s - (i : ℝ) * a :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) ha.le) _
    have hle : m j ≤ m i := hmono ht
    simp only [coeff, hposList, hnegList, sub_mul, Finset.sum_sub_distrib, sum_single_count]
    by_cases hj : j < c.bins
    · simp only [hj, lt_of_le_of_lt hij hj, ite_true]
      exact (sub_nonpos.mpr hle).trans hcost
    · simp only [hj, ite_false]
      split
      · linarith [hmass i]
      · simpa using hcost
  · contradiction

/-- Packing and nesting give every recognized Row 2 row. -/
theorem elementaryRow_sound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a) {c : Cell}
    (hlo : (c.aLo.val : ℝ) ≤ a) (hhi : a ≤ (c.aHi.val : ℝ)) {r : Row}
    (hr : elementaryRowOK c r = true) :
    ∑ i ∈ Finset.range c.bins, coeff r i * windowMass P a (cutoff - (i : ℝ) * a) ≤
      cost (c.position a) r :=
  elementaryRow_sound_at hP ha (by norm_num [cutoff, NQ.val_ofFrac]) hlo hhi hr

/-- The untrimmed pair rows follow from the corresponding budgeted projected-window cap. -/
theorem untrimmedRow_sound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (ha : 0 ≤ a) {h : ℕ} {rate : NQ}
    (hsingle : (h : ℝ) * cutoff ≤ 1)
    (hcap : ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → t ≤ cutoff → u ≤ cutoff →
      (h : ℝ) * (t + u) ≤ 1 + a → windowMass P a t + windowMass P a u ≤ (rate.val : ℝ) * a)
    {c : Cell} (hlo : (c.aLo.val : ℝ) ≤ a) (hhi : a ≤ (c.aHi.val : ℝ)) {r : Row}
    (hr : untrimmedRowOK h rate c r = true) :
    ∑ k ∈ Finset.range c.bins, coeff r k * windowMass P a (cutoff - (k : ℝ) * a) ≤
      cost (c.position a) r := by
  have hpos := Cell.position_mem hlo hhi
  let t (i : ℕ) := cutoff - (i : ℝ) * a
  let m (i : ℕ) := windowMass P a (t i)
  have ht (i : ℕ) : t i ≤ cutoff := sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) ha)
  have hm (i : ℕ) : 0 ≤ m i :=
    sub_nonneg.mpr (Shared.profile_monotone hP.toIsProfile (sub_le_self _ ha))
  have hz (s : ℝ) (hs : s ≤ 0) : windowMass P a s = 0 := by
    rw [windowMass, Shared.profile_of_nonpos hP.toIsProfile hs,
      Shared.profile_of_nonpos hP.toIsProfile ((sub_le_self s ha).trans hs), sub_self]
  have hclip (s : ℝ) : windowMass P a (max 0 s) = windowMass P a s := by
    rcases le_total s 0 with h | h
    · rw [max_eq_left h, hz s h, hz 0 le_rfl]
    · rw [max_eq_right h]
  unfold untrimmedRowOK at hr
  split at hr
  · rename_i i j hposList hnegList
    simp only [Bool.and_eq_true] at hr
    obtain ⟨⟨hbudget, hcostl⟩, hcostr⟩ := hr
    have hstart := cast_le hbudget
    norm_num [NQ.val_ofFrac, Rat.cast_div, Rat.cast_natCast, Nat.cast_mul,
      NQ.val_add, NQ.val_ofNat, NQ.val_nsmul, Rat.cast_add, Rat.cast_mul, Nat.cast_one,
      Nat.cast_add] at hstart
    have hmul := mul_le_mul_of_nonneg_left hlo
      (show 0 ≤ (h : ℝ) * ((i : ℝ) + j) + 1 by positivity)
    have hbudget' : (h : ℝ) * (t i + t j) ≤ 1 + a := by
      dsimp [t, cutoff]
      linarith
    have hcut : 0 ≤ cutoff := by norm_num [cutoff]
    have hbudgetClip : (h : ℝ) * (max 0 (t i) + max 0 (t j)) ≤ 1 + a := by
      rcases le_total (t i) 0 with hi | hi <;> rcases le_total (t j) 0 with hj | hj
      · rw [max_eq_left hi, max_eq_left hj, add_zero, mul_zero]
        linarith
      · rw [max_eq_left hi, max_eq_right hj, zero_add]
        exact ((mul_le_mul_of_nonneg_left (ht j) (Nat.cast_nonneg _)).trans hsingle).trans
          (le_add_of_nonneg_right ha)
      · rw [max_eq_right hi, max_eq_left hj, add_zero]
        exact ((mul_le_mul_of_nonneg_left (ht i) (Nat.cast_nonneg _)).trans hsingle).trans
          (le_add_of_nonneg_right ha)
      · simpa only [max_eq_right hi, max_eq_right hj] using hbudget'
    have hpair := hcap (max 0 (t i)) (max 0 (t j)) (le_max_left _ _) (le_max_left _ _)
      (max_le hcut (ht i)) (max_le hcut (ht j)) hbudgetClip
    rw [hclip, hclip] at hpair
    have hcost₀ : (rate.val : ℝ) * c.aLo.val ≤ r.costLo.val := by
      simpa only [NQ.val_mul, Rat.cast_mul] using cast_le hcostl
    have hcost₁ : (rate.val : ℝ) * c.aHi.val ≤ r.costHi.val := by
      simpa only [NQ.val_mul, Rat.cast_mul] using cast_le hcostr
    have hcost : (rate.val : ℝ) * a ≤ cost (c.position a) r := by
      calc
        _ = (1 - c.position a) * ((rate.val : ℝ) * c.aLo.val) +
            c.position a * ((rate.val : ℝ) * c.aHi.val) := by
              linear_combination -(rate.val : ℝ) * position_interpolate hlo hhi
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hcost₀ (sub_nonneg.mpr hpos.2))
          (mul_le_mul_of_nonneg_left hcost₁ hpos.1)
    change (∑ k ∈ Finset.range c.bins, coeff r k * m k) ≤ cost (c.position a) r
    simp only [coeff, hposList, hnegList, List.count_nil, Nat.cast_zero, sub_zero, sum_pair_count]
    have hsubset : (if i < c.bins then m i else 0) + (if j < c.bins then m j else 0) ≤ m i + m j := by
      refine add_le_add ?_ ?_
      · split
        · exact le_rfl
        · exact hm i
      · split
        · exact le_rfl
        · exact hm j
    exact hsubset.trans (hpair.trans hcost)
  · contradiction

/-- The two endpoint charges bound a paired row throughout its cell. This also
applies when the actual counting cutoff is smaller than the sampled cutoff. -/
theorem pairRow_sound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a) {h : ℕ} (hh : 2 ≤ h)
    (hs : 0 ≤ s) (hbudget : (h : ℝ) * s ≤ 1) (rate : NQ)
    (hcap : ∀ t u : ℝ, 0 ≤ t → t ≤ s → 0 ≤ u → u ≤ s →
      (h : ℝ) * (t + u) ≤ 1 + a → windowMass P a t + windowMass P a u ≤ (rate.val : ℝ) * a)
    {c : Cell} (hcut : s ≤ (sampling c).val) (hlo : (c.aLo.val : ℝ) ≤ a)
    (hhi : a ≤ (c.aHi.val : ℝ)) {r : Row} (hr : pairRowOK h rate c r = true) :
    ∑ k ∈ Finset.range c.bins, coeff r k * windowMass P a (s - (k : ℝ) * a) ≤
      cost (c.position a) r := by
  let m (k : ℕ) := windowMass P a (s - (k : ℝ) * a)
  have hm (k : ℕ) : 0 ≤ m k :=
    sub_nonneg.mpr (Shared.profile_monotone hP.toIsProfile (sub_le_self _ ha.le))
  have hθ := Cell.position_mem hlo hhi
  have hθ₀ := sub_nonneg.mpr hθ.2
  have hθ₁ := hθ.1
  have hreal : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  unfold pairRowOK at hr
  split at hr
  · rename_i i j hpos hneg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨hij, hcost₀⟩, hcost₁⟩ := hr
    let divr : ℝ := if i = j then 1 else 2
    have hd : 0 < divr := by dsimp [divr]; split <;> norm_num
    let F (x : ℝ) := (h : ℝ) * (2 * s) - (1 + ((h : ℝ) * ((i : ℝ) + j) + 1) * x)
    have hlin := position_interpolate hlo hhi
    have endpoint (x z : NQ) (hz : NQ.le (pairCost h i j rate (sampling c) x) z = true) :
        (rate.val : ℝ) * x.val ≤ z.val ∧
          (rate.val : ℝ) * x.val + F x.val / ((h : ℝ) * divr) ≤ z.val := by
      have hz' := cast_le hz
      simp only [pairCost, NQ.val_add, NQ.val_mul, NQ.val_divNat, NQ.val_tsub, NQ.val_nsmul,
        NQ.val_ofNat, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_max, Rat.cast_sub,
        Rat.cast_natCast, Rat.cast_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at hz'
      norm_num at hz'
      have hdivr : (if i = j then (h : ℝ) else h * 2) = (h : ℝ) * divr := by
        by_cases heq : i = j <;> simp [divr, heq]
      rw [hdivr, ← max_div_div_right (mul_nonneg hreal.le hd.le), zero_div, add_max, add_zero] at hz'
      obtain ⟨hz₁, hz₀⟩ := max_le_iff.mp hz'
      refine ⟨hz₀, ?_⟩
      refine (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (mul_nonneg hreal.le hd.le))).trans hz₁
      unfold F
      nlinarith only [mul_le_mul_of_nonneg_left hcut (show 0 ≤ 2 * (h : ℝ) by positivity)]
    have he₀ := endpoint c.aLo r.costLo hcost₀
    have he₁ := endpoint c.aHi r.costHi hcost₁
    have hleft : (rate.val : ℝ) * a ≤ cost (c.position a) r := by
      unfold cost
      nlinarith only [mul_le_mul_of_nonneg_left he₀.1 hθ₀, mul_le_mul_of_nonneg_left he₁.1 hθ₁,
        congrArg (fun x : ℝ => (rate.val : ℝ) * x) hlin]
    have hright : (rate.val : ℝ) * a + F a / ((h : ℝ) * divr) ≤ cost (c.position a) r := by
      let g (x : ℝ) := (rate.val : ℝ) * x + F x / ((h : ℝ) * divr)
      change g a ≤ cost (c.position a) r
      calc
        g a = g ((1 - c.position a) * c.aLo.val + c.position a * c.aHi.val) := congrArg g hlin.symm
        _ = (1 - c.position a) * g c.aLo.val + c.position a * g c.aHi.val := by dsimp [g, F]; ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left he₀.2 hθ₀) (mul_le_mul_of_nonneg_left he₁.2 hθ₁)
    have hgap : s - (i : ℝ) * a + (s - (j : ℝ) * a) - (1 + a) / (h : ℝ) = F a / h := by
      unfold F
      field_simp
      ring
    have hpair := T6.shiftedPairGap hP ha hh hij hs hbudget hcap
    have hcharge : max 0 (F a / h) / divr = max 0 (F a / ((h : ℝ) * divr)) := by
      calc
        _ = max (0 / (h : ℝ)) (F a / h) / divr := by rw [zero_div]
        _ = max 0 (F a) / ((h : ℝ) * divr) := by rw [max_div_div_right hreal.le, div_div]
        _ = _ := by rw [← max_div_div_right (mul_nonneg hreal.le hd.le), zero_div]
    rw [hgap] at hpair
    change m i + m j ≤ (rate.val : ℝ) * a + max 0 (F a / h) / divr at hpair
    rw [hcharge, add_max, add_zero] at hpair
    have hpair' : m i + m j ≤ cost (c.position a) r := hpair.trans (max_le hleft hright)
    change (∑ k ∈ Finset.range c.bins, coeff r k * m k) ≤ _
    simp only [coeff, hpos, hneg, List.count_nil, Nat.cast_zero, sub_zero, sum_pair_count]
    exact (add_le_add (by split <;> first | rfl | exact hm i)
      (by split <;> first | rfl | exact hm j)).trans hpair'
  · contradiction

end Erdos361.Row2.Dual
