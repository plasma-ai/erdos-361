module

public import Erdos361.Exact.FifthProfileResidualData
import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Outer.Bands.ProjectionCounts
import Erdos361.UpperBound.Outer.LowBands.Quotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict residual bound above half the fifth-band join

The top quotient limits the entire prefix to eleven fifty-seconds
of a period. This forces the minimum into a range where the sixfold,
sevenfold and eightfold Lev intervals suffice for every quotient order.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The rank bound on the top support controls the last window without
a correction term, even if the quotient order tends to infinity. -/
private theorem fifth_top_rank (D : FifthProfileData U S P a s)
    (hlarge : FifthLargeTop U S) (hl : 2 / 21 ≤ a) : 52 * P (4 / 21) ≤ 11 * a := by
  have hy := leastPositive_actualPeriod D.hP (by linarith)
  have hlim := Shared.projectedPrefixLimit U S P _ a D.hP.toIsProfile hy
    (fun n => ⌊(4 / 21 : ℝ) * n⌋₊) (4 / 21)
    (Shared.tendsto_div_of_abs_sub_le D.hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le (by norm_num))))
  rw [windowMass, Shared.profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
    (4 / 21 - a) (by linarith), sub_zero] at hlim
  apply le_of_tendsto_of_tendsto (hlim.const_mul 52) (D.hP.scale.const_mul 11)
  filter_upwards [D.hx, hlarge.1] with n hx hn
  obtain ⟨d, hd, hdx, -, htop, -⟩ := hn
  let E := ⌊(4 / 21 : ℝ) * n⌋₊
  let x := leastPositive (S n)
  have hd₀ : 0 < d := by omega
  have hcard := row_card_mul_le_projectedBandRow (S := S n) (Y := E) hx hd₀ hdx
  unfold projectedBandRow at hcard
  rw [image_cast_rowResidues hdx] at hcard
  have hrank : 52 * (rowResidues (S n) d E).card ≤ 11 * d := by
    have h : 5 * ((rowResidues (S n) d E).card - 1) + 2 ≤ d := htop.card
    omega
  have hbase : 52 * (rowResidues (S n) x E).card ≤ 11 * x := by
    apply Nat.le_of_mul_le_mul_right _ hd₀
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ hcard).trans (by
      rw [← mul_assoc, mul_comm (11 * x) d, mul_left_comm d 11 x, ← mul_assoc]
      exact Nat.mul_le_mul_right x hrank)
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hbase) (Nat.cast_nonneg n)

/-- For a competitive prefix the span allows only five pairs of
difference step and Lev parameter. No pair can avoid the target. -/
theorem fifth_profile_residual_high (D : FifthProfileData U S P a s)
    (hlarge : FifthLargeTop U S) (hl : 2 / 21 ≤ a) (hu : a ≤ 5 / 42) : False := by
  have hm := D.hj
  have ha := fifth_top_rank D hlarge hl
  have hp : 0 < P (4 / 21) := by linarith
  obtain ⟨L⟩ := A10.exists_prefixDonor D.hP (by norm_num) hp
  have hw := L.b_le
  have hspan := L.span
  have hdk : L.d * L.k ≤ 3 := by
    by_contra! h
    have h' : (4 : ℝ) ≤ L.d * (L.k : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h' hp.le]
  have hd := L.d_pos
  have hk := L.k_pos
  have hd₃ := (Nat.le_mul_of_pos_right L.d hk).trans hdk
  have hk₃ := (Nat.le_mul_of_pos_left L.k hd).trans hdk
  have hd420 : L.d ∣ 420 := by interval_cases L.d <;> decide
  have hmiss (h : ℕ) (hh : 6 ≤ h) (hdh : L.d ∣ h) :
      1 ≤ L.left h ∨ L.right h ≤ 1 := by
    by_contra! hbad
    exact L.no_straddle_of_dvd D.hP (by omega) hdh (D.hd.mono fun _ h => hd420.trans h) hbad
  interval_cases hd' : L.d
  · have h₇ := hmiss 7 (by decide) (by decide)
    have h₈ := hmiss 8 (by decide) (by decide)
    interval_cases hk' : L.k <;>
      norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk'] at hspan h₇ h₈ <;>
      rcases h₇ with h | h <;> rcases h₈ with h' | h' <;> linarith
  · have hk' : L.k = 1 := by omega
    have h₆ := hmiss 6 (by decide) (by decide)
    have h₈ := hmiss 8 (by decide) (by decide)
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk'] at hspan h₆ h₈
    rcases h₆ with h | h <;> rcases h₈ with h' | h' <;> linarith
  · have hk' : L.k = 1 := by omega
    have h₆ := hmiss 6 (by decide) (by decide)
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk'] at hspan h₆
    rcases h₆ with h | h <;> linarith

end Erdos361.Reciprocal
