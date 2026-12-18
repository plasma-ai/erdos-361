module

public import Erdos361.UpperBound.Rows.Row25.LowerWedgeW32Data
import Erdos361.UpperBound.Rows.Row25.HighWords
import Erdos361.UpperBound.Shared.Window
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # Integer cutoffs for W32 words -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row25

open Shared

/-- Literal floors retain the integer inheritance gates. -/
theorem lowerWedge_literalFloor_inherit {t u : ℝ} (hu : 0 ≤ u) {k : ℕ}
    (h : (k : ℝ) * t ≤ u) (ht : 0 ≤ t) (n : ℕ) :
    k * ⌊t * n⌋₊ ≤ ⌊u * n⌋₊ := by
  apply (Nat.le_floor_iff (mul_nonneg hu (Nat.cast_nonneg n))).mpr
  push_cast
  calc (k : ℝ) * (⌊t * n⌋₊ : ℝ) ≤ k * (t * n) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg ht (Nat.cast_nonneg n)))
          (Nat.cast_nonneg k)
    _ ≤ u * n := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)

/-- Use literal floors for a strict budget and a common inward trim at
equality. Both choices preserve the integer inheritance gates. -/
theorem lowerWedge_wordCutoffs {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    {y : ℕ → ℕ} (hy : IsActualPeriod U S y a)
    {h : ℕ} (t : Fin h → ℝ) (ht : ∀ i, 0 ≤ t i) (hb : ∑ i, t i ≤ 1 + a) :
    ∃ T : Fin h → ℕ → ℕ,
      (∀ i, Tendsto (fun n => (T i n : ℝ) / n) U (𝓝 (t i))) ∧
      (∀ᶠ n in U, ∑ i, T i n + 1 ≤ n + y n) ∧
      (∀ i j (k : ℕ), (k : ℝ) * t i ≤ t j → ∀ n, k * T i n ≤ T j n) ∧
      (∑ i, t i < 1 + a → ∀ i n, T i n = ⌊t i * n⌋₊) := by
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  rcases lt_or_eq_of_le hb with hs | heq
  · refine ⟨fun i n => ⌊t i * n⌋₊, ?_, high_floorBudget hP hy hone ht hs, ?_, fun _ _ _ => rfl⟩
    · intro i
      exact tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (ht i)))
    · exact fun i j k hj n => lowerWedge_literalFloor_inherit (ht j) hj (ht i) n
  · obtain ⟨T, -, hlim, hword, -, -, hfit⟩ :=
      inwardTrimWithInheritance U S P y a (fun n => n) 1 h t hP.toIsProfile hy hone
        (by linarith [hy.pos]) ht hb
    exact ⟨T, hlim, hword, hfit, fun hbad => (ne_of_lt hbad heq).elim⟩

end Erdos361.Row25
