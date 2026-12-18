module

public import Erdos361.Exact.FinalSwitchFloors
public import Erdos361.Exact.TriangularEstimate

/-!
# The fourth-band table on multiples of 420

The common endpoint has no prime row. There the interval wins
below half and the plateau wins above half.
-/

@[expose] public section

namespace Erdos361.Reciprocal

def FourthClass (p : ℕ) (l b : ℝ) (n : ℕ) : Prop :=
  420 ∣ n ∧ ((p = 11 ∧ l = 2 / 9 ∧ b = 19 / 80 ∧ ¬ 11 ∣ n) ∨
    (p = 13 ∧ l = 41 / 180 ∧ b = 47 / 200 ∧ 4620 ∣ n ∧ ¬ 13 ∣ n) ∨
    (p = 9 ∧ l = 7 / 30 ∧ b = 7 / 30 ∧ 60060 ∣ n))

noncomputable def fourthTableLow (p : ℕ) (s l b : ℝ) (N n : ℕ) : ℕ :=
  if b ≤ s then N - n / 5 + 2 + triangularInverse (n - 4 * N + 5)
  else if s ≤ l then n / 30 + 6 else finalRampCount p 2 N n + 4

noncomputable def fourthTableHigh (p : ℕ) (s l b : ℝ) (N n : ℕ) : ℕ :=
  if s ≤ l then n / 2 - N + n / 30 + 1
  else if b ≤ s then n / 2 - n / 5 + 1 else n / 2 - N + finalRampCount p 2 N n + 1

end Erdos361.Reciprocal
