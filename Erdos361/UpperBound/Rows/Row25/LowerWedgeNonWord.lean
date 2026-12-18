module

public import Erdos361.UpperBound.Rows.Row25.LowerWedge
public import Erdos361.Certificates.Row25High.Physical
public import Erdos361.UpperBound.Rows.Row25.UpperRatioDirect
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeLev
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Erdos361.UpperBound.Rows.Row25.Top
import Erdos361.UpperBound.Rows.Row25.HighPureRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Physical rows other than W32 in the Row 25 lower wedge -/

@[expose] public section

open Filter

namespace Erdos361.Row25

open Shared Certificates.Row25High Certificates.Row25Upper

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- On the seam the effective cutoff is nine times the least scale. Its ratio
to the scale is constant, even when the original ratio varies. -/
def LowerWedgeCell.effective (L : LowerWedgeCell) : Cell :=
  if L.seam then
    ⟨9 * (L.zlo * L.slo), 9 * (L.zhi * L.shi), 1 / 9, 1 / 9, L.windows, .empty⟩
  else
    ⟨L.slo, L.shi, L.zlo, L.zhi, L.windows, .empty⟩

theorem LowerWedgeCell.contains_effective {L : LowerWedgeCell}
    (hlo : (L.slo : ℝ) ≤ s) (hhi : s ≤ (L.shi : ℝ))
    (hzlo : (L.zlo : ℝ) * s ≤ a) (hzhi : a ≤ (L.zhi : ℝ) * s)
    (hl : 0 ≤ (L.zlo : ℝ)) (hr : 0 ≤ (L.zhi : ℝ)) (ha : a ≤ 1 / 10) :
    L.effective.Contains (L.cutoff s a) a := by
  cases h : L.seam with
  | false =>
      simpa [LowerWedgeCell.effective, LowerWedgeCell.cutoff, h, Cell.Contains] using
        (show (L.slo : ℝ) ≤ s ∧ s ≤ (L.shi : ℝ) ∧ (L.zlo : ℝ) * s ≤ a ∧
          a ≤ (L.zhi : ℝ) * s ∧ a ≤ 1 / 10 from ⟨hlo, hhi, hzlo, hzhi, ha⟩)
  | true =>
      simp only [LowerWedgeCell.effective, LowerWedgeCell.cutoff, h, ite_true, Cell.Contains]
      push_cast
      obtain ⟨h₀, h₁⟩ := And.intro (mul_le_mul_of_nonneg_left hlo hl)
        (mul_le_mul_of_nonneg_left hhi hr)
      exact ⟨by linarith, by linarith, by linarith, by linarith, ha⟩

/-- Each stored row is compared coordinate by coordinate with the physical inequality. -/
inductive LowerWedgeNonWord where
  | width (i : ℕ)
  | top
  | nesting (i : ℕ)
  | five
  | seven
  | lev (i : ℕ)

def LowerWedgeNonWord.coefficient : LowerWedgeNonWord → ℕ → ℤ
  | .width i, j => slotCoeff i j
  | .top, j => slotCoeff 0 j
  | .nesting i, j => slotCoeff (i + 1) j - slotCoeff i j
  | .five, j => slotCoeff 1 j
  | .seven, j => slotCoeff 2 j
  | .lev i, j => prefixCoeff i j

def LowerWedgeNonWord.check (k : LowerWedgeNonWord) (L : LowerWedgeCell)
    (r : Certificates.Row3Gap.Row) : Bool :=
  let c := L.effective
  (List.range L.windows).all (fun j => decide (Certificates.Row3Gap.coeff r j = k.coefficient j)) &&
    decide (0 < L.zlo ∧ 0 < L.zhi) &&
    match k with
    | .width i => decide (i < L.windows ∧ min c.scaleHi (c.spanBound i) ≤ r.cap)
    | .top => decide (0 < L.windows ∧ c.scaleHi / 4 ≤ r.cap)
    | .nesting i => decide (i + 1 < L.windows ∧ 0 ≤ r.cap)
    | .five => firstOK c none && decide (1 < L.windows ∧ firstCost c none ≤ r.cap)
    | .seven => secondOK c none && decide (2 < L.windows ∧ secondCost c none ≤ r.cap)
    | .lev i => decide (i < L.windows) && lowerWedgeDonorOK c i r.cap

private theorem lowerWedge_sum_slot (m : ℕ → ℝ) {K i : ℕ} (hi : i < K) :
    (∑ j ∈ Finset.range K, (slotCoeff i j : ℝ) * m j) = m i := by
  rw [Finset.sum_eq_single i]
  · simp [slotCoeff]
  · intro j _ hj
    simp [slotCoeff, hj]
  · intro h
    exact (h (Finset.mem_range.mpr hi)).elim

private theorem lowerWedge_suffix_le (hP : StandingProfile U S P a) (t : ℝ) {K i : ℕ}
    (hi : i < K) :
    (∑ j ∈ Finset.range K, (prefixCoeff i j : ℝ) * windowMass P a (t - (j : ℝ) * a)) ≤
      P (t - (i : ℝ) * a) := by
  let f (j : ℕ) := (prefixCoeff i j : ℝ) * windowMass P a (t - (j : ℝ) * a)
  change (∑ j ∈ Finset.range K, f j) ≤ _
  rw [show K = i + (K - i) by omega, Finset.sum_range_add]
  have hz : ∑ j ∈ Finset.range i, f j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [f, prefixCoeff, (Finset.mem_range.mp hj).not_ge]
  rw [hz, zero_add]
  simp only [f, prefixCoeff, Nat.le_add_right, ite_true, Int.cast_one, one_mul]
  rw [high_group_eq_window, windowMass]
  linarith only [profile_nonneg hP.toIsProfile
    (t - (i : ℝ) * a - ((K - i : ℕ) : ℝ) * a)]

/-- The checked coordinate row holds for the standing profile on its closed cell. -/
theorem lowerWedge_nonWord_sound {L : LowerWedgeCell} {r : Certificates.Row3Gap.Row}
    {k : LowerWedgeNonWord} (hcheck : k.check L r = true)
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 4620 ∣ n)
    (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) (ha : 1 / 40 ≤ a)
    (ha' : a ≤ 1593 / 8000 * s) (hex : bound s < P s)
    (hlo : (L.slo : ℝ) ≤ s) (hhi : s ≤ (L.shi : ℝ))
    (hzlo : (L.zlo : ℝ) * s ≤ a) (hzhi : a ≤ (L.zhi : ℝ) * s)
    (hcut : L.cutoff s a ≤ s) (hslots : (L.windows : ℝ) * a ≤ L.cutoff s a) :
    ∑ j ∈ Finset.range L.windows, (Certificates.Row3Gap.coeff r j : ℝ) *
      windowMass P a (L.cutoff s a - (j : ℝ) * a) ≤ (r.cap : ℝ) := by
  simp only [LowerWedgeNonWord.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hcoeff, hrat⟩, hk⟩ := hcheck
  let c := L.effective
  let t := L.cutoff s a
  let m (j : ℕ) := windowMass P a (t - (j : ℝ) * a)
  have ha₀ : 0 < a := by linarith
  have ha₁ : a ≤ 1 / 10 := by linarith
  have hzL : (0 : ℝ) < L.zlo := by exact_mod_cast hrat.1
  have hzR : (0 : ℝ) < L.zhi := by exact_mod_cast hrat.2
  have hc : c.Contains t a := L.contains_effective hlo hhi hzlo hzhi hzL.le hzR.le ha₁
  have hz₀ : (0 : ℝ) < c.zLo := by
    cases h : L.seam <;> simp [c, LowerWedgeCell.effective, h, hzL]
  have hz₁ : (0 : ℝ) < c.zHi := by
    cases h : L.seam <;> simp [c, LowerWedgeCell.effective, h, hzR]
  have hu := high_scale_le hc hz₁.le
  have ht : 4 * a ≤ t := by
    cases h : L.seam <;> simp [t, LowerWedgeCell.cutoff, h] <;> linarith
  have hslot (i : ℕ) (hi : i < L.windows) : a ≤ t - (i : ℝ) * a := by
    have hn : (i : ℝ) + 1 ≤ L.windows := by exact_mod_cast (show i + 1 ≤ L.windows by omega)
    nlinarith only [mul_le_mul_of_nonneg_right hn ha₀.le, hslots]
  have heq : (∑ j ∈ Finset.range L.windows, (Certificates.Row3Gap.coeff r j : ℝ) * m j) =
      ∑ j ∈ Finset.range L.windows, (k.coefficient j : ℝ) * m j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hcoeff j (List.mem_range.mpr (Finset.mem_range.mp hj))]
  change (∑ j ∈ Finset.range L.windows, (Certificates.Row3Gap.coeff r j : ℝ) * m j) ≤ _
  rw [heq]
  cases k with
  | width i =>
      obtain ⟨hi, hcap⟩ := of_decide_eq_true hk
      simp only [LowerWedgeNonWord.coefficient, lowerWedge_sum_slot m hi]
      have hb := high_block_le_host hP ha₀.le (hslot i hi) 1
      have hw := high_span_le hc hz₀ hz₁ i
      have hm : m i ≤ min (c.scaleHi : ℝ) (c.spanBound i : ℝ) := by
        simpa [m] using hb.trans (min_le_min (by simpa using hu) hw)
      exact hm.trans (by exact_mod_cast hcap)
  | top =>
      obtain ⟨hi, hcap⟩ := of_decide_eq_true hk
      simp only [LowerWedgeNonWord.coefficient, lowerWedge_sum_slot m hi]
      have hy := leastPositive_actualPeriod hP ha₀
      have hm := (windowMassBounds U S P _ a hP.toIsProfile hy).1 hcut
      have htop := windowMass_le_quarter hP hdiv hs hs' ha ha₁ hex
      have hc' : (c.scaleHi : ℝ) / 4 ≤ r.cap := by exact_mod_cast hcap
      simpa [m, t] using (show windowMass P a (L.cutoff s a) ≤ r.cap by linarith)
  | nesting i =>
      obtain ⟨hi, hcap⟩ := of_decide_eq_true hk
      simp only [LowerWedgeNonWord.coefficient, Int.cast_sub, sub_mul, Finset.sum_sub_distrib,
        lowerWedge_sum_slot m hi, lowerWedge_sum_slot m (show i < L.windows by omega)]
      have hy := leastPositive_actualPeriod hP ha₀
      have hm : m (i + 1) ≤ m i := by
        apply (windowMassBounds U S P _ a hP.toIsProfile hy).1
        push_cast
        linarith
      have hc' : (0 : ℝ) ≤ r.cap := by exact_mod_cast hcap
      linarith
  | five =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      simp only [LowerWedgeNonWord.coefficient, lowerWedge_sum_slot m hk.2.1]
      have hb : m 1 ≤ (firstCost c none : ℝ) := by
        simpa [m] using upper_first_le hP hdiv hc hz₀ hz₁ ha₀ ht (p := none) hk.1
      exact hb.trans (by exact_mod_cast hk.2.2)
  | seven =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      simp only [LowerWedgeNonWord.coefficient, lowerWedge_sum_slot m hk.2.1]
      have hb : m 2 ≤ (secondCost c none : ℝ) := by
        simpa [m] using upper_second_le hP hdiv hc hz₀ hz₁ ha₀ ht (p := none) hk.1
      exact hb.trans (by exact_mod_cast hk.2.2)
  | lev i =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      exact (lowerWedge_suffix_le hP t hk.1).trans
        (lowerWedge_lev_row hP hdiv hc ha₀ hz₀ hz₁ (hslot i hk.1) hk.2)

end Erdos361.Row25
