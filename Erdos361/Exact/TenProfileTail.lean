module

public import Erdos361.Exact.TenProfileDefs
import Erdos361.UpperBound.Rows.Row2.Assembly
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Terminal density at 3/10

The upper bound at 921/3080 already forces the entire interval
above it to be filled up to a vanishing fraction of the target.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

theorem ten_profile_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hm : 3 / 55 ≤ P (3 / 10)) :
    P (3 / 10) = 3 / 55 ∧ P (3 / 10) - P (921 / 3080) = 3 / 10 - 921 / 3080 := by
  have hrow := Row2.holds (921 / 3080) (by norm_num) (by norm_num)
  have hbound := Shared.profileLeOfThreshold (U : Filter ℕ) S P 4620 (921 / 3080) _
    hP.toIsProfile (by norm_num) ((hS.mono fun _ hn => hn.1).and hP.omits) hrow
  norm_num at hbound
  have := Shared.profile_sub_le hP.toIsProfile (by norm_num : (921 : ℝ) / 3080 ≤ 3 / 10)
  constructor <;> linarith

end Erdos361.Reciprocal
