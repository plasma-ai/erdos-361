module

public import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Anchors.A3.Overlap
import Erdos361.UpperBound.Rows.T7.DonorSums
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Donor sums on the plateau beginning at three eighths

For a prefix of step one with second or third Lev parameter, its
double and triple sums need more sites than reflection permits in
their union and intersection.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The sixth block and the span bounds place the prefix inside
the range for the donor sums bound with no charged non-members. -/
theorem eighth_plateau_donor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s t b : ℝ} {y : ℕ → ℕ} {ρ : ZMod 1} {j : ℕ}
    (hP : StandingProfile U S P a) (ht : t = min s ((1 + a) / 3) - a)
    (hs : s < 23 / 60) (ha : 2 / 15 < a) (ha' : a < 13 / 80) (hp : 7 / 240 < P t)
    (hpa : 1 / 6 < a + P t) (hmin : 1 / 12 - max (s - 1 / 3) (a / 3) ≤ P t)
    (hb : b ≤ t) (hj : 2 ≤ j) (hj' : j ≤ 3)
    (hlo : (j : ℝ) * P t ≤ b - a) (hhi : b - a ≤ ((j : ℝ) + 1) * P t)
    (h6 : 1 ≤ 6 * a + 2 * j * (b - a) - j * (j + 1) * P t)
    (hlim : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b))
    (hblock : ∀ᶠ n in U, y n ∈ prefixMembers (S n) ⌊t * n⌋₊ ∧
      (leastPositive (S n) : ZMod 1) = ρ ∧
      differenceStep (prefixMembers (S n) ⌊t * n⌋₊) (leastPositive (S n)) = 1 ∧
      leastPositive (S n) ∈ prefixMembers (S n) ⌊t * n⌋₊ ∧
      prefixMembers (S n) ⌊t * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n)) : False := by
  have hgate : 2 * P t ≤ b - a ∧ 1 < 4 * a + 2 * b ∧ 1 < a + 4 * b := by
    interval_cases j <;> norm_num at hlo hhi h6 <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
  have h3b : 3 * b ≤ 1 - 2 * a := by linarith [min_le_right s ((1 + a) / 3)]
  let X (n : ℕ) := prefixMembers (S n) ⌊t * n⌋₊
  let x (n : ℕ) := leastPositive (S n)
  have hX : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P t)) := hP.tendsto t
  have hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a) := hP.scale
  have hcard := A3.eventually_linear_neg hP.le_atTop hX hlim
    (α := -1) (β := 0) (γ := 0) (δ := 3) (by linarith)
  have h₁ := A3.eventually_linear_neg hP.le_atTop hx hlim
    (α := 0) (β := 3) (γ := -1) (δ := 0) (by linarith)
  have h₂ := A3.eventually_linear_neg hP.le_atTop hx hlim
    (α := -4) (β := -2) (γ := 1) (δ := 0) (by linarith [hgate.2.1])
  have h₃ := A3.eventually_linear_neg hP.le_atTop hx hlim
    (α := -1) (β := -4) (γ := 1) (δ := 0) (by linarith [hgate.2.2])
  have hsum := T7.donorSums_le (M := fun _ => ∅) (k := fun n => n) (μn := fun _ => 0)
    hP.le_atTop (by
      filter_upwards [hP.omits, hblock, hcard, h₁, h₂, h₃]
        with n hn ⟨hy, _, hd, hx', hsub⟩ hcard h₁ h₂ h₃
      refine ⟨hn, fun z hz => (mem_prefixMembers.mp hz).2, hx', hy, hsub, hd,
        ?_, ?_, ?_, ?_, by simp, by omega, by omega, by simp⟩
      · exact_mod_cast (show (3 : ℝ) ≤ (X n).card by linarith)
      · exact_mod_cast (show 3 * (y n : ℝ) ≤ n by linarith)
      · exact_mod_cast (show (n : ℝ) ≤ 4 * x n + 2 * y n by linarith)
      · exact_mod_cast (show (n : ℝ) ≤ x n + 4 * y n by linarith))
    hX hx hlim (tendsto_const_nhds.congr fun n => (zero_div (n : ℝ)).symm)
  rw [min_eq_right hgate.1, max_eq_right h3b, min_eq_left (by linarith : 2 * a ≤ 1 - 3 * b)]
    at hsum
  rcases max_choice (s - 1 / 3) (a / 3) with h | h <;> rw [h] at hmin <;>
    rcases min_choice (b - a) (3 * P t) with h' | h' <;> rw [h'] at hsum <;>
    linarith only [hmin, hsum, h3b, hs, ha, ha']

end Erdos361.Reciprocal
