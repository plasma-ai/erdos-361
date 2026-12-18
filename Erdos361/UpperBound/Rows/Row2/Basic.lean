module

public import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.NormNum

/-! # Parameters for middle row 2 -/

@[expose] public section

open Filter

namespace Erdos361.Row2

/-- The cutoff of middle row 2. -/
noncomputable def cutoff : ℝ := 921 / 3080

/-- The proposed bound for the profile at the cutoff. -/
noncomputable def bound : ℝ := 3 / 56

/-- The upper endpoint of the first scale range. -/
noncomputable def shortEnd : ℝ := 414127999 / 32541250000

/-- The lower endpoint of the range using window duals. -/
noncomputable def dualStart : ℝ := 27 / 1000

/-- The common endpoint of the dual and high-scale ranges. -/
noncomputable def highStart : ℝ := 1223 / 29260

/-- The common endpoint of the high-scale and exterior ranges. -/
noncomputable def exteriorStart : ℝ := 151 / 2310

/-- A positive least member is a member of the submonoid. -/
theorem leastPositive_mem {S : AddSubmonoid ℕ} (h : 0 < leastPositive S) :
    leastPositive S ∈ S := by
  classical
  have hne : {x : ℕ | 0 < x ∧ x ∈ S}.Nonempty := by
    by_contra hnone
    rw [Set.not_nonempty_iff_eq_empty] at hnone
    simp [leastPositive, hnone] at h
  exact (Nat.sInf_mem hne).2

/-- A positive minimum scale supplies an actual period. -/
theorem minimumPeriod {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile l S P a) (hmin : ∀ᶠ n in l, 0 < leastPositive (S n)) (ha : 0 < a) :
    IsActualPeriod l S (fun n => leastPositive (S n)) a :=
  ⟨hmin.mono fun _ hn => leastPositive_mem hn, hP.scale, ha⟩

end Erdos361.Row2
