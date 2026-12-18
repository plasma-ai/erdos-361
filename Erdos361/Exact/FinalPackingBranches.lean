module

public import Erdos361.Exact.FinalPackingBranchesGates
public import Erdos361.Exact.FinalPackingBranchesSpan
public import Erdos361.Exact.FinalPackingScore
import Erdos361.Exact.FinalPackingAnchor
import Erdos361.Exact.FinalPackingParity
import Erdos361.UpperBound.Rows.T7.AdjacentPeriods
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Donor selection at equality above the X7 reduction

The physical branches use the open gap for their span and the strict
block comparisons for their endpoint caps. Each cell retains its own
parity and unit support restrictions.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row24 Certificates.Row24UpperPacking

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Select a lower bound for the donor top compatible with the report and cell. -/
private theorem select_branch (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hs₀ : 61 / 140 ≤ s) (hs₁ : s < 4 / 9)
    (haβ : a ≤ (24 * s - 7) / 33) (haMax : a ≤ 27 / 250)
    (heq : P s = (5 * s - 1) / 11) (habove : AboveX7 a s)
    {c : Cell} (hc : c ∈ cells) (hbox : c.Contains a s)
    (D : UpperPackingDonor U S P a s)
    (R : UpperPackingReports U S P a s ((5 * s - 1) / 11) ((24 * s - 7) / 33)) :
    ∃ b ≤ D.top, UpperPackingBranch s a ((5 * s - 1) / 11) ((24 * s - 7) / 33)
      (P (s - 3 * a)) (c.unitSurplus = true ∨ max R.d₁ R.d₂ = 0 ∧ R.upper = a)
      (c.parity = false) b := by
  obtain ⟨ha, hflat, hr, -⟩ := final_packing_upper_floor hP h420 hs₀ hs₁ haβ heq habove
  have ha₀ : 0 ≤ a := by linarith
  have hp : 0 < P (s - 3 * a) := by linarith
  have hg : (24 * s - 7) / 33 ≤ (5 * s - 1) / 11 := by linarith
  have hgap := final_packing_span D hP ha₀ haβ hg hr hflat
  have h₉ : 9 * a + 2 * (s - 4 * a) < 1 := by linarith
  by_cases hW : 4 ≤ D.step * D.parameter
  · obtain ⟨hu, hb⟩ := D.wide hp.le hW
    exact ⟨_, hb, .wide hu⟩
  have hd : D.step ≤ 3 := by
    have h := Nat.mul_le_mul_left D.step D.parameter_pos
    omega
  have hk : D.parameter ≤ 3 := by
    have h := Nat.mul_le_mul_right D.parameter D.step_pos
    omega
  have smallCases (d k : ℕ) (hd₀ : 1 ≤ d) (hd : d ≤ 3) (hk₀ : 1 ≤ k) (hk : k ≤ 3)
      (hdk : ¬ 4 ≤ d * k) :
      (d = 1 ∧ k = 1) ∨ (d = 1 ∧ k = 2) ∨ (d = 1 ∧ k = 3) ∨
        (d = 2 ∧ k = 1) ∨ (d = 3 ∧ k = 1) := by
    interval_cases d <;> interval_cases k <;> omega
  have htype := smallCases D.step D.parameter D.step_pos hd D.parameter_pos hk hW
  rcases htype with ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩
  · rw [hd, Nat.cast_one, one_mul] at hgap
    have hx := T7.eventually_pos_leastPositive hP.toIsProfile (show 0 < P s by linarith)
    have hanchor := upperPacking_fourNinths hP (h420.and hx) ha₀ (by linarith)
    exact final_packing_unit D R hP h420 hd hk ha₀ (by linarith) hr heq hgap hg h₉
      (by linarith) (by linarith) (by linarith) hanchor (final_packing_unit_test hc hbox)
  · obtain ⟨hu, h9, hb⟩ := D.unitTwo hP h420 hd hk h₉
    exact ⟨_, hb, .unitTwo hu h9⟩
  · obtain ⟨hu, ⟨h9, hb⟩ | ⟨h9, hb⟩⟩ := D.unitThree hP h420 hd hk
    · exact ⟨_, hb, .unitThreeLeft hu h9⟩
    · exact ⟨_, hb, .unitThreeRight hu h9⟩
  · rw [hd, Nat.cast_ofNat] at hgap
    have hpar : c.parity = false := by
      cases h : c.parity
      · rfl
      exact (final_packing_parity hP h420 hs₀ hs₁ haβ haMax heq habove D R hd hk hc hbox h).elim
    obtain ⟨hu, h8, h10, hb⟩ :=
      D.stepTwo hP h420 hd hk hgap (sub_nonneg.mpr hg) (by linarith) (by linarith)
    exact ⟨_, hb, .stepTwo hpar hu h8 h10⟩
  · exact (D.stepThree_false hP h420 hd hk hp h₉ (by linarith)).elim

/-- Equality would give a numerical branch, a deficit and a five-slot arm whose
score reaches the benchmark. All the witnesses use the same donor mass. -/
theorem final_packing_branches (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hs₀ : 61 / 140 ≤ s) (hs₁ : s < 4 / 9)
    (haβ : a ≤ (24 * s - 7) / 33) (haMax : a ≤ 27 / 250)
    (heq : P s = (5 * s - 1) / 11) (habove : AboveX7 a s)
    {c : Cell} (hc : c ∈ cells) (hbox : c.Contains a s) :
    ∃ b d f : ℝ,
      UpperPackingBranch s a ((5 * s - 1) / 11) ((24 * s - 7) / 33) (P (s - 3 * a))
        (c.unitSurplus = true ∨ d = 0 ∧ f = a) (c.parity = false) b ∧
      UpperPackingDeficit s a (P (s - 3 * a)) d ∧
      UpperPackingArm s a (P (s - 3 * a)) ((24 * s - 7) / 33) ((5 * s - 1) / 11) f ∧
      (5 * s - 1) / 11 ≤ 13 * P (s - 3 * a) / 16 + 3 * (a + d) / 4 +
        3 * f / 16 + packingTrimCost s a b := by
  obtain ⟨D, R, hscore⟩ := final_packing_score hP h420 hs₀ hs₁ haβ haMax heq habove
  obtain ⟨b, hb, hbr⟩ := select_branch hP h420 hs₀ hs₁ haβ haMax heq habove hc hbox D R
  exact ⟨b, _, _, hbr, final_packing_deficit R, R.arm, hscore b hb⟩


end Erdos361.Reciprocal
