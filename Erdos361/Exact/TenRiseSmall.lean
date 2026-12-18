module

public import Erdos361.Exact.TenRiseData
import Erdos361.Exact.TenRiseSmallBase
import Erdos361.Exact.TenRiseSmallFew
import Erdos361.Exact.TenRiseSmallMedium
import Erdos361.UpperBound.General.JoinStrips
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window

/-! # The minimum scale at the start of the order-ten ramp is at least 5/56 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- With a positive minimum the projected prefix is the mass of
the last window. Its monotonicity allows the finite word bounds and
the reversed block argument to apply. -/
theorem ten_rise_small {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 < a) (hm : P (921 / 3080) = 3 / 56) (hproj : TenRiseProjection P a) :
    5 / 56 ≤ a := by
  have hx : IsActualPeriod U S (fun n => leastPositive (S n)) a :=
    ⟨hS.mono (fun _ hn => leastPositive_mem_of_pos hn.2), hP.scale, ha⟩
  have h : TenRiseScale P a :=
    ⟨ha, hm, Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale,
      (Shared.windowMassBounds U S P _ a hP.toIsProfile hx).1, hproj⟩
  by_contra! hb
  rcases le_total a (921 / 30800) with hle | hge
  · exact ten_rise_small_medium h ha hle
  · exact ten_rise_small_few h hge hb

end Erdos361.Reciprocal
