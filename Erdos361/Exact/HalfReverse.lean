module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reversed windows near one half

Choose the first number of windows whose total length exceeds 4/9.
Trimming the cutoff to satisfy the pair budget still leaves too much
mass for the reversed windows if the least positive member is small.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A positive scale of a competitive profile must exceed the threshold
for the reflected trim. -/
theorem half_reverse {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile U S P a)
    (hc : 17 / 36 < c) (_hch : c ≤ 1 / 2) (hm : c - 1 / 3 ≤ P c) (ha : 0 < a)
    (hpair : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ c → 2 * (u + v) ≤ 1 + a →
      windowMass P a u + windowMass P a v ≤ a / 2) :
    2 - 4 * c < a := by
  by_contra! hsmall
  have ha' : a < 1 / 9 := by linarith
  let K := ⌊4 / 9 / a⌋₊ + 1
  have hK : 4 / 9 < K * a := by
    rw [← div_lt_iff₀ ha]
    dsimp [K]
    push_cast
    exact Nat.lt_floor_add_one _
  have hK' : ((K : ℝ) - 1) * a ≤ 4 / 9 := by
    rw [← le_div_iff₀ ha]
    dsimp [K]
    push_cast
    rw [add_sub_cancel_right]
    exact Nat.floor_le (by positivity)
  -- The first cap covers the prefix. The second enforces the pair budget.
  let t := min c (min (((K : ℝ) + 1) * a) ((1 + (2 * K - 1) * a) / 4))
  have ht : K * a / 4 + 1 / 3 < t := by
    refine lt_min ?_ (lt_min ?_ ?_) <;> linarith
  have htc : t ≤ c := min_le_left _ _
  have htK : t ≤ ((K : ℝ) + 1) * a :=
    (min_le_right _ _).trans (min_le_left _ _)
  have htB : t ≤ (1 + (2 * K - 1) * a) / 4 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hcut (i : ℕ) (hi : i < K) : 0 ≤ t - i * a ∧ t - i * a ≤ c := by
    have hi' : (i : ℝ) + 1 ≤ K := by exact_mod_cast hi
    have hiK := mul_le_mul_of_nonneg_right hi' ha.le
    have hi0 : 0 ≤ (i : ℝ) * a := by positivity
    constructor <;> linarith
  have hbound : P t ≤ K * a / 4 := by
    apply T3.profile_le_of_reversePairs hP htK
    intro i hi
    obtain ⟨hu, hu'⟩ := hcut i hi
    obtain ⟨hv, hv'⟩ := hcut (K - 1 - i) (by omega)
    have hsum := T3.reversePair_sum (a := a) (c := t) hi
    rcases le_total (t - i * a) (t - ((K - 1 - i : ℕ) : ℝ) * a) with h | h
    · exact hpair _ _ hu h hv' (by linarith)
    · rw [add_comm]
      exact hpair _ _ hv h hu' (by linarith)
  linarith [Shared.profile_sub_le hP.toIsProfile htc]

end Erdos361.Reciprocal
