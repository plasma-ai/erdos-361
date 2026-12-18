module

public import Erdos361.Exact.TenProfileDefs
import Erdos361.Exact.TenProfileSmallBase
import Erdos361.Exact.TenProfileSmallFew
import Erdos361.Exact.TenProfileSmallMedium
import Erdos361.UpperBound.General.JoinStrips
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window

/-! # The minimum scale at the order-ten cutoff exceeds 19/220 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- With a positive minimum the projected prefix is the mass of
the last window. Its monotonicity allows the finite word bounds and
the reversed block argument to apply. -/
theorem ten_profile_small {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 < a) (hm : P (3 / 10) = 3 / 55) (hproj : TenProjection P a) :
    19 / 220 < a := by
  have hx : IsActualPeriod U S (fun n => leastPositive (S n)) a :=
    ⟨hS.mono (fun _ hn => leastPositive_mem_of_pos hn.2), hP.scale, ha⟩
  have h : TenScale P a :=
    ⟨ha, hm, Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale,
      (Shared.windowMassBounds U S P _ a hP.toIsProfile hx).1, hproj⟩
  apply lt_of_not_ge
  intro hb
  rcases le_total a (3 / 80) with hle | hge
  · exact ten_small_medium h ha hle
  · exact ten_small_few h hge hb

end Erdos361.Reciprocal
