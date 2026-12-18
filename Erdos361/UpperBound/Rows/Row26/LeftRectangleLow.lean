module

public import Erdos361.Certificates.MovingCells.Sound
public import Erdos361.UpperBound.Rows.Row26.Low
public import Erdos361.Certificates.Row26Left.RectangleLow
import Erdos361.Certificates.Row26Left.RectangleLowData
import Erdos361.Certificates.Row26Left.RectangleLowSuffix
import Erdos361.UpperBound.Rows.Row26.LeftPureEight
import Erdos361.UpperBound.Rows.Row26.Widths
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T5b.Reverse
import Erdos361.UpperBound.Shared.Window
import Erdos361.UpperBound.Rows.T5b.Lev
import Erdos361.UpperBound.Rows.T6.ShiftedStrip
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The first band of left Apéry rectangles -/

@[expose] public section

open Filter

namespace Erdos361.Row26

open Shared Certificates Certificates.MovingCells Certificates.Row26Left.RectangleLow
open Certificates.LevBranches (rectangleLowSuffix rectangleLowSuffix_extra rectangleLowSuffix_steps)

private theorem low_suffix {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 4620 ∣ n)
    (hl : 133 / 440 ≤ s) (hr : s ≤ 6139 / 20240)
    (ha₀ : 31353 / 1144000 ≤ a) (ha₁ : a ≤ 47369 / 1716000) :
    P (s - 10 * a) ≤ 3823 / 10296000 := by
  have h := T5b.levScore (s := s) rectangleLowSuffix_extra rectangleLowSuffix_steps
    (by norm_num [rectangleLowSuffix, NQ.val_ofFrac]) rfl hP hD
    (by norm_num [rectangleLowSuffix, NQ.val_ofFrac]; exact hl)
    (by norm_num [rectangleLowSuffix, NQ.val_ofFrac]; linarith only [hr])
    (by norm_num [rectangleLowSuffix, NQ.val_ofFrac]; exact ha₀)
    (by norm_num [rectangleLowSuffix, NQ.val_ofFrac]; exact ha₁)
    (by simp [rectangleLowSuffix])
    (by norm_num [rectangleLowSuffix, Certificates.LevBranches.Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]; linarith)
    (by simp [rectangleLowSuffix])
  have htop : Certificates.LevBranches.rectangleLowSuffix.top s a = 6139 / 20240 - 10 * a := by
    norm_num [Certificates.LevBranches.rectangleLowSuffix, Certificates.LevBranches.Box.top, NQ.val_ofFrac,
      SQ.val_negate, SQ.val_ofNQ, sub_eq_add_neg]
  rw [htop] at h
  norm_num [Certificates.LevBranches.rectangleLowSuffix, SQ.val_ofNQ, NQ.val_ofFrac] at h
  exact (profile_monotone hP.toIsProfile (sub_le_sub_right hr _)).trans h

/-- The interpolated cost of a row at the actual cutoff and scale. -/
noncomputable def rectangleCost (B : Geometry) (r : Row) (s a : ℝ) : ℝ :=
  r.cost (position B.s0.val B.s1.val s) (position B.a0.val B.a1.val a)

/-- A common affine bound is dominated by the four-corner row cost. -/
theorem affine_cost {B : Geometry} {r : Row} {s a p q c : ℝ}
    (hs₀ : (B.s0.val : ℝ) ≤ s) (hs₁ : s ≤ B.s1.val)
    (ha₀ : (B.a0.val : ℝ) ≤ a) (ha₁ : a ≤ B.a1.val)
    (h00 : p * B.s0.val + q * B.a0.val + c ≤ r.cost00.val)
    (h01 : p * B.s0.val + q * B.a1.val + c ≤ r.cost01.val)
    (h10 : p * B.s1.val + q * B.a0.val + c ≤ r.cost10.val)
    (h11 : p * B.s1.val + q * B.a1.val + c ≤ r.cost11.val) :
    p * s + q * a + c ≤ rectangleCost B r s a := by
  let θ := position B.s0.val B.s1.val s
  let φ := position B.a0.val B.a1.val a
  obtain ⟨hθ₀, hθ₁, hθ⟩ := position_spec hs₀ hs₁
  obtain ⟨hφ₀, hφ₁, hφ⟩ := position_spec ha₀ ha₁
  change 0 ≤ θ at hθ₀
  change θ ≤ 1 at hθ₁
  change 0 ≤ φ at hφ₀
  change φ ≤ 1 at hφ₁
  change (1 - θ) * (B.s0.val : ℝ) + θ * B.s1.val = s at hθ
  change (1 - φ) * (B.a0.val : ℝ) + φ * B.a1.val = a at hφ
  calc
    _ = (1 - θ) * ((1 - φ) * (p * B.s0.val + q * B.a0.val + c) +
        φ * (p * B.s0.val + q * B.a1.val + c)) +
        θ * ((1 - φ) * (p * B.s1.val + q * B.a0.val + c) +
        φ * (p * B.s1.val + q * B.a1.val + c)) := by
          rw [← hθ, ← hφ]
          ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left h00 (sub_nonneg.mpr hφ₁))
          (mul_le_mul_of_nonneg_left h01 hφ₀)) (sub_nonneg.mpr hθ₁))
      (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left h10 (sub_nonneg.mpr hφ₁))
          (mul_le_mul_of_nonneg_left h11 hφ₀)) hθ₀)

/-- A single marked column contributes its window when present. -/
theorem single_count (m : ℕ → ℝ) (n j : ℕ) :
    (∑ i ∈ Finset.range n, ([j].count i : ℝ) * m i) = if j < n then m j else 0 := by
  simp_rw [show ∀ i : ℕ, ([j].count i : ℝ) * m i = if i = j then m j else 0 by
    intro i
    by_cases h : i = j
    · subst i
      simp
    · simp [h, Ne.symm h]]
  simp [Finset.sum_ite_eq', Finset.mem_range]

/-- Two marked columns contribute both windows, including repeats. -/
theorem pair_count (m : ℕ → ℝ) (n i j : ℕ) :
    (∑ k ∈ Finset.range n, ([i, j].count k : ℝ) * m k) =
      (if i < n then m i else 0) + (if j < n then m j else 0) := by
  rw [show [i, j] = [i] ++ [j] by rfl]
  simp only [List.count_append, Nat.cast_add, add_mul, Finset.sum_add_distrib, single_count]

/-- A suffix of marked columns gives the interval sum. -/
theorem suffix_count (m : ℕ → ℝ) (n i : ℕ) (hi : i ≤ n) :
    (∑ k ∈ Finset.range n, ((List.range' i (n - i)).count k : ℝ) * m k) =
      ∑ k ∈ Finset.Ico i n, m k := by
  have h := Finset.sum_filter (s := Finset.range n) (p := fun j => i ≤ j) (f := m)
  have he : (Finset.range n).filter (fun j => i ≤ j) = Finset.Ico i n := by
    ext j
    simp [Finset.mem_range, Finset.mem_Ico, and_comm]
  rw [he] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn := Finset.mem_range.mp hk
  by_cases hki : i ≤ k
  · have hm : k ∈ List.range' i (n - i) := List.mem_range'_1.mpr ⟨hki, by omega⟩
    rw [List.count_eq_one_of_mem List.nodup_range' hm]
    simp [hki]
  · have hm : k ∉ List.range' i (n - i) := fun he => hki (List.mem_range'_1.mp he).1
    simp [List.count_eq_zero_of_not_mem hm, hki]

/-- Interpret the checked packing, nesting, pair, pure-eight and short donor rows. -/
theorem rectangle_base_row_of_gates {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {B : Geometry} {kind : Rule} {r : Row} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 11 / 36) (haL : 133 / 5720 ≤ a)
    (hDouble : WindowPairCapUpTo P a s)
    (hTriple : ∀ u v : ℝ, 0 ≤ u → u ≤ s → 0 ≤ v → v ≤ s → (3 : ℝ) * (u + v) ≤ 1 + a →
      windowMass P a u + windowMass P a v ≤ 48 / 133 * a)
    (hEight : ∀ t : ℝ, 1 / 40 ≤ a → 0 ≤ t → 8 * t ≤ 1 + a → windowMass P a t ≤ a / 7)
    (hsl : (B.s0.val : ℝ) ≤ s) (hsr : s ≤ B.s1.val)
    (hal : (B.a0.val : ℝ) ≤ a) (har : a ≤ B.a1.val) (hreach : s ≤ ((B.bins : ℝ) + 1) * a)
    (hok : rowOK B (kind, r) = true) :
    ∑ i ∈ Finset.range B.bins, coeff r i * windowMass P a (s - i * a) ≤ rectangleCost B r s a := by
  unfold rowOK at hok
  obtain ⟨hkind, hc⟩ := Bool.and_eq_true_iff.mp hok
  simp only [decide_eq_true_eq] at hc
  obtain ⟨hp, hn, c00, c01, c10, c11⟩ := hc
  change r.pos = positive B.bins kind at hp
  change r.neg = negative kind at hn
  have c00' : (r.cost00.val : ℝ) = cap kind B.s0.val B.a0.val := by exact_mod_cast c00
  have c01' : (r.cost01.val : ℝ) = cap kind B.s0.val B.a1.val := by exact_mod_cast c01
  have c10' : (r.cost10.val : ℝ) = cap kind B.s1.val B.a0.val := by exact_mod_cast c10
  have c11' : (r.cost11.val : ℝ) = cap kind B.s1.val B.a1.val := by exact_mod_cast c11
  have ha : 0 < a := by linarith only [haL]
  have hs : 0 ≤ s := by linarith only [hs₀]
  let m (i : ℕ) := windowMass P a (s - (i : ℝ) * a)
  change ∑ i ∈ Finset.range B.bins, coeff r i * m i ≤ rectangleCost B r s a
  have pay (p q c : ℝ) (hcap : ∀ x y : ℚ, p * x + q * y + c ≤ (cap kind x y : ℝ)) :
      p * s + q * a + c ≤ rectangleCost B r s a :=
    affine_cost hsl hsr hal har
      (by simpa only [c00'] using hcap B.s0.val B.a0.val)
      (by simpa only [c01'] using hcap B.s0.val B.a1.val)
      (by simpa only [c10'] using hcap B.s1.val B.a0.val)
      (by simpa only [c11'] using hcap B.s1.val B.a1.val)
  cases kind with
  | physical i =>
    have hi : i < B.bins := of_decide_eq_true hkind
    have h₀ : 0 ≤ rectangleCost B r s a := by
      have H := pay 0 0 0 (fun x y => by
        simp only [cap, Rat.cast_max, Rat.cast_zero, zero_mul, add_zero]
        exact le_max_left _ _)
      simpa using H
    have h₁ : s - ((i : ℝ) + 1) * a ≤ rectangleCost B r s a := by
      have H := pay 1 (-((i : ℝ) + 1)) 0 (fun x y => by
        simp only [cap, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_mul,
          Rat.cast_natCast, Rat.cast_add, Rat.cast_one]
        linarith only [le_max_right (0 : ℝ) ((x : ℝ) - ((i : ℝ) + 1) * y)])
      linarith only [H]
    have h : m i ≤ max 0 (s - (i : ℝ) * a - a) := by
      let t := s - (i : ℝ) * a
      have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
      change windowMass P a t ≤ max 0 (t - a)
      unfold windowMass
      by_cases ht : a ≤ t
      · have h := profile_sub_le hP.toIsProfile ht
        rw [hz a le_rfl, sub_zero] at h
        exact (sub_le_self _ (profile_nonneg hP.toIsProfile _)).trans (h.trans (le_max_right _ _))
      · have ht' : t ≤ a := le_of_not_ge ht
        rw [hz t ht', hz (t - a) (by linarith), sub_self]
        exact le_max_left _ _
    rw [show s - (i : ℝ) * a - a = s - ((i : ℝ) + 1) * a by ring] at h
    simpa only [coeff, hp, hn, positive, negative, List.count_nil, Nat.cast_zero,
      sub_zero, single_count, hi, ite_true, m] using h.trans (max_le h₀ h₁)
  | nested i =>
    have hi : i + 1 < B.bins := of_decide_eq_true hkind
    have H : 0 ≤ rectangleCost B r s a := by
      simpa using pay 0 0 0 (fun x y => by simp [cap])
    have hm := (windowMassBounds U S P _ a hP.toIsProfile (leastPositive_actualPeriod hP ha)).1
    have ht : s - ((i + 1 : ℕ) : ℝ) * a ≤ s - (i : ℝ) * a := by push_cast; linarith
    have h := (sub_nonpos.mpr (hm ht)).trans H
    simpa only [coeff, hp, hn, positive, negative, sub_mul, Finset.sum_sub_distrib,
      single_count, hi, show i < B.bins by omega, ite_true, m] using h
  | pair h i j =>
    have hk : (h = 2 ∨ h = 3) ∧ i ≤ j ∧ j < B.bins := of_decide_eq_true hkind
    obtain ⟨hord, hij, hj⟩ := hk
    let rate : ℝ := if h = 2 then 1 / 2 else 48 / 133
    let loss : ℝ := if i = j then 1 else 1 / 2
    have hgate : ∀ u v, 0 ≤ u → u ≤ s → 0 ≤ v → v ≤ s → (h : ℝ) * (u + v) ≤ 1 + a →
        windowMass P a u + windowMass P a v ≤ rate * a := by
      rcases hord with rfl | rfl
      · intro u v hu hus hv hvs hb
        have hm := hDouble u v hu hus hv hvs (by simpa using hb)
        dsimp [rate]
        linarith only [hm]
      · intro u v hu hus hv hvs hb
        simpa [rate] using hTriple u v hu hus hv hvs (by exact_mod_cast hb)
    have harity : 2 ≤ h := by omega
    have hbudget : (h : ℝ) * s ≤ 1 := by rcases hord with rfl | rfl <;> norm_num <;> linarith
    have hpair := T6.shiftedPairGap hP ha harity hij hs hbudget hgate
    have hgap : s - (i : ℝ) * a + (s - (j : ℝ) * a) - (1 + a) / (h : ℝ) =
        2 * s - 1 / (h : ℝ) - ((i : ℝ) + (j : ℝ) + 1 / (h : ℝ)) * a := by ring
    rw [hgap] at hpair
    have hloss : 0 ≤ loss := by dsimp [loss]; split <;> norm_num
    have hcapR (x y : ℚ) : (cap (.pair h i j) x y : ℝ) =
        rate * y + loss * max 0 (2 * x - 1 / (h : ℝ) - ((i : ℝ) + (j : ℝ) + 1 / (h : ℝ)) * y) := by
      simp only [cap, Rat.cast_add, Rat.cast_mul, Rat.cast_max, Rat.cast_sub, Rat.cast_div,
        Rat.cast_natCast, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, apply_ite, rate, loss]
    have hL : rate * a ≤ rectangleCost B r s a := by
      have H := pay 0 rate 0 (fun x y => by
        rw [hcapR, zero_mul, zero_add, add_zero]
        exact le_add_of_nonneg_right (mul_nonneg hloss (le_max_left _ _)))
      simpa using H
    have hR : rate * a + loss * (2 * s - 1 / (h : ℝ) - ((i : ℝ) + (j : ℝ) + 1 / (h : ℝ)) * a) ≤
        rectangleCost B r s a := by
      have H := pay (2 * loss) (rate - loss * ((i : ℝ) + (j : ℝ) + 1 / (h : ℝ))) (-(loss * (1 / (h : ℝ))))
        (fun x y => by
          rw [hcapR]
          have h := mul_le_mul_of_nonneg_left
            (le_max_right (0 : ℝ) (2 * x - 1 / (h : ℝ) - ((i : ℝ) + (j : ℝ) + 1 / (h : ℝ)) * y)) hloss
          linarith only [h])
      linarith only [H]
    have hcharge : ∀ x : ℝ, max 0 x / (if i = j then (1 : ℝ) else 2) = loss * max 0 x := by
      intro x
      by_cases hx : i = j <;> simp [loss, hx]; ring
    rw [hcharge, mul_max_of_nonneg _ _ hloss, mul_zero, add_max, add_zero] at hpair
    simpa only [coeff, hp, hn, positive, negative, List.count_nil, Nat.cast_zero,
      sub_zero, pair_count, hj, hij.trans_lt hj, ite_true, m] using hpair.trans (max_le hL hR)
  | eight i =>
    obtain ⟨hi, hfloor, hb⟩ : i < B.bins ∧ 1 / 40 ≤ B.a0.val ∧
        8 * (B.s1.val - i * B.a0.val) ≤ 1 + B.a0.val := of_decide_eq_true hkind
    have hfloor' : (1 / 40 : ℝ) ≤ B.a0.val := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hfloor
    have hb' : 8 * ((B.s1.val : ℝ) - i * B.a0.val) ≤ 1 + B.a0.val := by exact_mod_cast hb
    have hbudget : 8 * (s - (i : ℝ) * a) ≤ 1 + a := by
      have H := mul_le_mul_of_nonneg_left hal (Nat.cast_nonneg (α := ℝ) i)
      linarith only [H, hal, hsr, hb']
    have hm : m i ≤ a / 7 := by
      by_cases ht : 0 ≤ s - (i : ℝ) * a
      · exact hEight _ (hfloor'.trans hal) ht hbudget
      · have ht' := le_of_not_ge ht
        dsimp [m, windowMass]
        rw [profile_of_nonpos hP.toIsProfile ht', profile_of_nonpos hP.toIsProfile (by linarith), sub_self]
        linarith
    have hbnd : a / 7 ≤ rectangleCost B r s a := by
      have H := pay 0 (1 / 7) 0 (fun x y => by
        simp only [cap, Rat.cast_div, Rat.cast_ofNat]
        ring_nf
        exact le_rfl)
      linarith only [H]
    simpa only [coeff, hp, hn, positive, negative, List.count_nil, Nat.cast_zero,
      sub_zero, single_count, hi, ite_true] using hm.trans hbnd
  | suffix i =>
    obtain ⟨rfl, hi, hsEnd, hl, hu⟩ : i = 10 ∧ i ≤ B.bins ∧ B.s1.val ≤ 6139 / 20240 ∧
        31353 / 1144000 ≤ B.a0.val ∧ B.a1.val ≤ 47369 / 1716000 := of_decide_eq_true hkind
    have hsEnd' : (B.s1.val : ℝ) ≤ 6139 / 20240 := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hsEnd
    have hl' : (31353 / 1144000 : ℝ) ≤ B.a0.val := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hl
    have hu' : (B.a1.val : ℝ) ≤ 47369 / 1716000 := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hu
    have hm := low_suffix hP (hclass.mono fun _ h => h.1) hs₀ (hsr.trans hsEnd')
      (hl'.trans hal) (har.trans hu')
    have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (s - B.bins * a)
      (by linarith only [hreach])
    have H : (3823 / 10296000 : ℝ) ≤ rectangleCost B r s a := by
      simpa using pay 0 0 (3823 / 10296000) (fun x y => by norm_num [cap])
    simp only [coeff, hp, hn, positive, negative, List.count_nil, Nat.cast_zero, sub_zero]
    rw [suffix_count m B.bins 10 hi, Finset.sum_Ico_eq_sub _ hi]
    dsimp [m]
    rw [sum_windowMass_range, sum_windowMass_range, hzero]
    norm_num
    linarith only [hm, H]

/-- Interpret the original low-band rows using the left doubled and eighth-power gates. -/
theorem rectangle_base_row {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {B : Geometry} {kind : Rule} {r : Row} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 7 / 23) (haL : 133 / 5720 ≤ a) (haR : a ≤ 39 / 1000)
    (hTriple : ∀ u v : ℝ, 0 ≤ u → u ≤ s → 0 ≤ v → v ≤ s → (3 : ℝ) * (u + v) ≤ 1 + a →
      windowMass P a u + windowMass P a v ≤ 48 / 133 * a)
    (hex : bound s < P s) (hsl : (B.s0.val : ℝ) ≤ s) (hsr : s ≤ B.s1.val)
    (hal : (B.a0.val : ℝ) ≤ a) (har : a ≤ B.a1.val) (hreach : s ≤ ((B.bins : ℝ) + 1) * a)
    (hok : rowOK B (kind, r) = true) :
    ∑ i ∈ Finset.range B.bins, coeff r i * windowMass P a (s - i * a) ≤ rectangleCost B r s a := by
  apply rectangle_base_row_of_gates hP hclass hs₀ (hs₁.trans (by norm_num)) haL ?_ hTriple ?_
    hsl hsr hal har hreach hok
  · intro u v hu hus hv hvs hb
    have hm := doubledGate hs₀ hs₁ U S P a hP hclass haL (haR.trans (by norm_num)) hex
      u v hu hus hv hvs (by simpa using hb)
    linarith only [hm]
  · intro t ht₀ ht hb
    exact rectangleEightGate hP hclass hs₀ (hs₁.trans (by norm_num)) ht₀ (haR.trans (by norm_num))
      hex ht hb

/-- The exact shifted allocation check at either rectangle rate. -/
theorem rectangle_shifted_wide {B : Geometry} {s a : ℝ} {θ : ℚ}
    (hθpos : 0 < (θ : ℝ)) (hθcap : (θ : ℝ) ≤ 24 / 133)
    (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 11 / 36) (haL : 133 / 5720 ≤ a) (haR : a ≤ 1 / 25)
    (hsl : (B.s0.val : ℝ) ≤ s) (hsr : s ≤ B.s1.val)
    (hal : (B.a0.val : ℝ) ≤ a) (har : a ≤ B.a1.val)
    (hchecked : (List.range' 7 7).all (shiftedOK B θ) = true) :
    min ((⌊s / a⌋₊ + 1) * (θ : ℝ) * a)
      (⌊s / a⌋₊ * (θ : ℝ) * a + max 0 (s - 1 / 6 - (3 * ⌊s / a⌋₊ - 2) * a / 6)) ≤ bound s := by
  let k : ℕ := ⌊s / a⌋₊
  have ha : 0 < a := by linarith only [haL]
  have hs : 0 ≤ s := by linarith only [hs₀]
  have hK₀ : (k : ℝ) * a ≤ s := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hs ha.le))
  have hK₁ : s < ((k : ℝ) + 1) * a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (s / a))
  have hl : 7 ≤ k := by
    apply Nat.le_floor
    apply (le_div_iff₀ ha).mpr
    norm_num
    linarith only [haR, hs₀]
  have hr : k < 14 := by
    by_contra! h
    have h' : (14 : ℝ) ≤ k := by exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_right h' ha.le
    linarith only [hm, haL, hK₀, hs₁]
  have hk : (7 : ℝ) ≤ k := by exact_mod_cast hl
  have hcheck := List.all_eq_true.mp hchecked k
    (List.mem_range'_1.mpr ⟨hl, by omega⟩)
  unfold shiftedOK at hcheck
  split at hcheck
  · rename_i h
    rcases h with h | h
    · have h' : (B.s1.val : ℝ) < (k : ℝ) * B.a0.val := by exact_mod_cast h
      have h'' := (mul_le_mul_of_nonneg_left hal (Nat.cast_nonneg (α := ℝ) k)).trans (hK₀.trans hsr)
      exact (not_lt_of_ge h'' h').elim
    · have h' : ((k : ℝ) + 1) * B.a1.val ≤ (B.s0.val : ℝ) := by exact_mod_cast h
      have h'' := (mul_le_mul_of_nonneg_left har (show (0 : ℝ) ≤ k + 1 by positivity)).trans (h'.trans hsl)
      exact (not_lt_of_ge h'' hK₁).elim
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcheck
  have hflat : (k : ℝ) * (θ : ℝ) * a ≤ bound s := by
    have h := mul_le_mul_of_nonneg_left hK₀ hθpos.le
    unfold bound
    linarith only [h, hs₀, mul_le_mul_of_nonneg_right hθcap hs]
  rcases hcheck with (hlean | htrim) | hpeak
  · have hcost : ((k : ℝ) + 1) * (θ : ℝ) * B.a1.val ≤ bound (B.s0.val : ℝ) := by
      have h : ((leanCost θ k B.a1.val : ℚ) : ℝ) ≤ (goal B.s0.val : ℝ) := by exact_mod_cast hlean
      simpa only [leanCost, goal, bound, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
        Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat] using h
    have hmono := mul_le_mul_of_nonneg_left har (show 0 ≤ ((k : ℝ) + 1) * (θ : ℝ) by positivity)
    exact (min_le_left _ _).trans (by unfold bound at *; linarith only [hcost, hmono, hsl])
  · have hr := List.all_eq_true.mp htrim B.s1.val (by simp)
    have hc := of_decide_eq_true (List.all_eq_true.mp hr B.a0.val (by simp))
    have hbound : ((trimCost θ k B.s1.val B.a0.val : ℚ) : ℝ) ≤ (goal B.s1.val : ℝ) := by exact_mod_cast hc
    simp only [trimCost, goal, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_zero,
      Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_max, Rat.cast_ofNat] at hbound
    have h₀ := le_max_right (0 : ℝ)
      ((B.s1.val : ℝ) - 1 / 6 - (3 * (k : ℝ) - 2) * B.a0.val / 6)
    have hc₀ : (k : ℝ) * (θ : ℝ) - (3 * (k : ℝ) - 2) / 6 ≤ 0 := by
      linarith only [hk, mul_le_mul_of_nonneg_left hθcap (Nat.cast_nonneg (α := ℝ) k)]
    have hmul := mul_le_mul_of_nonpos_left hal hc₀
    have h' : (k : ℝ) * (θ : ℝ) * a + (s - 1 / 6 - (3 * (k : ℝ) - 2) * a / 6) ≤ bound s := by
      unfold bound
      linarith only [h₀, hbound, hmul, hsr]
    apply (min_le_right _ _).trans
    change (k : ℝ) * (θ : ℝ) * a + max 0 (s - 1 / 6 - (3 * (k : ℝ) - 2) * a / 6) ≤ bound s
    rw [add_max, add_zero]
    exact max_le hflat h'
  · have hend (x : NQ) (hx : x.val ∈ [B.s0.val, B.s1.val]) :
        ((k : ℝ) + 1) * (θ : ℝ) * (6 * (x.val : ℝ) - 1) ≤
          (3 * (k : ℝ) - 2 + 6 * (θ : ℝ)) * bound (x.val : ℝ) := by
      have hd : 0 < 3 * (k : ℝ) - 2 + 6 * (θ : ℝ) := by linarith only [hk, hθpos]
      have hq : peakCost θ k x.val ≤ goal x.val := (of_decide_eq_true (List.all_eq_true.mp hpeak _ hx)).1
      have h : ((peakCost θ k x.val : ℚ) : ℝ) ≤ (goal x.val : ℝ) := by exact_mod_cast hq
      simp only [peakCost, goal, Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
        Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat] at h
      have h' := (div_le_iff₀ hd).mp h
      simpa [mul_comm, bound] using h'
    obtain ⟨hθ₀, hθ₁, hθ⟩ := position_spec hsl hsr
    let τ := position B.s0.val B.s1.val s
    change 0 ≤ τ at hθ₀
    change τ ≤ 1 at hθ₁
    change (1 - τ) * (B.s0.val : ℝ) + τ * B.s1.val = s at hθ
    have hpeak' : ((k : ℝ) + 1) * (θ : ℝ) * (6 * s - 1) ≤
        (3 * (k : ℝ) - 2 + 6 * (θ : ℝ)) * bound s := by
      rw [← hθ]
      have h := add_le_add
        (mul_le_mul_of_nonneg_left (hend B.s0 (by simp)) (sub_nonneg.mpr hθ₁))
        (mul_le_mul_of_nonneg_left (hend B.s1 (by simp)) hθ₀)
      unfold bound at h ⊢
      linarith only [h]
    by_cases hz : s - 1 / 6 - (3 * (k : ℝ) - 2) * a / 6 ≤ 0
    · apply (min_le_right _ _).trans
      change (k : ℝ) * (θ : ℝ) * a + max 0 (s - 1 / 6 - (3 * (k : ℝ) - 2) * a / 6) ≤ bound s
      rw [max_eq_left hz, add_zero]
      exact hflat
    · change min (((k : ℝ) + 1) * (θ : ℝ) * a)
        ((k : ℝ) * (θ : ℝ) * a + max 0 (s - 1 / 6 - (3 * (k : ℝ) - 2) * a / 6)) ≤ bound s
      rw [max_eq_right (le_of_not_ge hz)]
      by_contra! h
      obtain ⟨hX, hY⟩ := lt_min_iff.mp h
      have hc₁ : (0 : ℝ) < (3 * k - 2) / 6 - (k : ℝ) * (θ : ℝ) := by
        linarith only [hk, mul_le_mul_of_nonneg_left hθcap (Nat.cast_nonneg (α := ℝ) k)]
      have hc₂ : (0 : ℝ) < (k + 1) * (θ : ℝ) := by positivity
      nlinarith only [hpeak', mul_lt_mul_of_pos_left hX hc₁, mul_lt_mul_of_pos_left hY hc₂]

/-- Specialize the shifted allocation check to the left rectangles. -/
theorem rectangle_shifted {B : Geometry} {s a : ℝ} {θ : ℚ}
    (hθpos : 0 < (θ : ℝ)) (hθcap : (θ : ℝ) ≤ 24 / 133)
    (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 7 / 23) (haL : 133 / 5720 ≤ a) (haR : a ≤ 39 / 1000)
    (hsl : (B.s0.val : ℝ) ≤ s) (hsr : s ≤ B.s1.val)
    (hal : (B.a0.val : ℝ) ≤ a) (har : a ≤ B.a1.val)
    (hchecked : (List.range' 7 7).all (shiftedOK B θ) = true) :
    min ((⌊s / a⌋₊ + 1) * (θ : ℝ) * a)
      (⌊s / a⌋₊ * (θ : ℝ) * a + max 0 (s - 1 / 6 - (3 * ⌊s / a⌋₊ - 2) * a / 6)) ≤ bound s := by
  exact rectangle_shifted_wide hθpos hθcap hs₀ (hs₁.trans (by norm_num)) haL (haR.trans (by norm_num))
    hsl hsr hal har hchecked

/-- Replay a checked first-band cover with the doubled and tripled comparisons for its cutoff. -/
theorem rectanglesLow_of_gates {s : ℝ} (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 11 / 36)
    {start finish : NQ} (hstart : (start.val : ℝ) ≤ s) (hfinish : s ≤ (finish.val : ℝ))
    (hcutoff : (start.val : ℝ) < finish.val) {slabs : List Certificates.Row26Left.RectangleLow.Slab}
    (hslabs : ∀ slab ∈ slabs, slab.ok = true)
    (hcover : cutoffCover finish (slabs.map fun slab => (slab.lo, slab.hi)) start = true)
    (hdoubled : ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
      StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n) →
        133 / 5720 ≤ a → a ≤ 7 / 250 → bound s < P s → WindowPairCapUpTo P a s)
    (htriple : PairGate4620On s ((1 - 3 * s) / 5) (7 / 250) s 3 (48 / 133)) :
    ScaledPrefixBound 4620 s (bound s) (133 / 5720) (7 / 250) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ haL haR hex => ?_
  have ha : 0 < a := by linarith only [haL]
  obtain ⟨cut, hcut, hc₀, hc₁⟩ := cutoffCover_sound hfinish _ start hstart hcutoff hcover
  obtain ⟨slab, hslab, rfl⟩ := List.mem_map.mp hcut
  obtain ⟨hchecks, hcover⟩ := Bool.and_eq_true_iff.mp (hslabs slab hslab)
  have haL' : ((NQ.ofFrac 133 5720).val : ℝ) ≤ a := by simpa [NQ.val_ofFrac] using haL
  have haR' : a ≤ ((NQ.ofFrac 7 250).val : ℝ) := by simpa [NQ.val_ofFrac] using haR
  obtain ⟨c, hcmem, hsl, hsr, hal, har⟩ := scaleCover_sound hc₀ hc₁ haR' _
    (NQ.ofFrac 133 5720) haL' (by norm_num [NQ.val_ofFrac]) hcover
  obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hcmem
  have hw := List.all_eq_true.mp hchecks W hW
  change (W.box.s0.val : ℝ) ≤ s at hsl
  change s ≤ (W.box.s1.val : ℝ) at hsr
  change (W.box.a0.val : ℝ) ≤ a at hal
  change a ≤ (W.box.a1.val : ℝ) at har
  have hTriple := htriple U S P a hP hclass (by linarith only [hs₀, haL]) haR hex
  have hTriple' (u v : ℝ) (hu : 0 ≤ u) (hus : u ≤ s) (hv : 0 ≤ v) (hvs : v ≤ s)
      (hb : (3 : ℝ) * (u + v) ≤ 1 + a) : windowMass P a u + windowMass P a v ≤ 48 / 133 * a :=
    hTriple u v hu hus hv hvs (by exact_mod_cast hb)
  apply hex.not_ge
  cases hplan : W.plan with
  | shifted =>
    have h := shiftedAllocation_of_gate hP (by linarith only [hs₀]) ha
      (by linarith only [hs₁, haR]) hTriple'
    have hshift := rectangle_shifted_wide (θ := 24 / 133) (by norm_num) (by norm_num)
      hs₀ hs₁ haL (haR.trans (by norm_num)) hsl hsr hal har (by simpa only [Witness.ok, hplan] using hw)
    exact h.trans (by simpa [Rat.cast_div] using hshift)
  | dual rows =>
    simp only [Witness.ok, hplan, Bool.and_eq_true] at hw
    let c := W.box.cell (rows.map Prod.snd)
    have hcap : s ≤ ((W.box.bins : ℝ) + 1) * a :=
      hsr.trans ((cellOK_reach hw.2).trans
        (mul_le_mul_of_nonneg_left hal (by positivity)))
    have hb : P s ≤ c.slope.val * s + c.intercept.val :=
      T5b.profile_le_of_cell hP ha hw.2 hsl hsr hal har fun r hr => by
        obtain ⟨rw, hrw, rfl⟩ := List.mem_map.mp hr
        exact rectangle_base_row_of_gates hP hclass hs₀ hs₁ haL
          (hdoubled U S P a hP (hclass.mono fun _ hn => hn.1) haL haR hex) hTriple'
          (fun t ht₀ ht hb => rectangleEightGate hP hclass hs₀ hs₁ ht₀ (haR.trans (by norm_num)) hex ht hb)
          hsl hsr hal har hcap (List.all_eq_true.mp hw.1 rw hrw)
    norm_num [c, Geometry.cell, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] at hb
    unfold bound
    linarith only [hb]

/-- The first Apéry band uses the shifted allocation and the checked doubled, tripled,
eightfold and short donor rows. -/
theorem leftRectanglesLow {s : ℝ} (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 7 / 23) :
    ScaledPrefixBound 4620 s (bound s) (133 / 5720) (7 / 250) := by
  refine rectanglesLow_of_gates hs₀ (hs₁.trans (by norm_num))
    (start := NQ.ofFrac 133 440) (finish := NQ.ofFrac 7 23)
    (by simpa [NQ.val_ofFrac] using hs₀) (by simpa [NQ.val_ofFrac] using hs₁)
    (by norm_num [NQ.val_ofFrac]) slabs_ok cover_ok ?_ (tripledGate coreWidths_shifted hs₀ hs₁)
  intro U S P a hP hclass haL _ hex
  exact movingDoubled hP hclass haL hs₀ hs₁ hex

end Erdos361.Row26
