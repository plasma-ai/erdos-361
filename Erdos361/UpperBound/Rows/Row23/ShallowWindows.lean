module

public import Erdos361.UpperBound.Rows.Row23.Assembly
import Erdos361.Certificates.Row23Windows.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two closed shallow window ranges on the Row 23 ramp -/

@[expose] public section

namespace Erdos361.Row23

open Certificates Certificates.Row23Windows

/-- The checked rectangle covers give both shallow bounds. -/
theorem shallowBounds : ShallowBounds := by
  constructor
  · intro U S P a s hP hclass ha ha₀ ha₁ hs₀ hs₁
    refine claim5Cover hP hclass ?_ hs₀ hs₁ ha (by linarith only [ha₁])
      (fun h => False.elim ((by decide : Claim.five ≠ Claim.seven) h))
    norm_num [Box.Inside, NQ.val, NQ.den]
    exact ⟨hs₀, hs₁, ha₀, ha₁⟩
  · intro U S P a s hP hclass ha ha₀ ha₁ hs₀ hs₁
    refine claim7Cover hP hclass ?_ hs₀ hs₁ ha ha₁ (fun _ => ha₀)
    norm_num [Box.Inside, NQ.val, NQ.den]
    exact ⟨hs₀, hs₁, ha₀, ha₁⟩

/-- The signed-phase bounds suffice for the Row 23 ramp. -/
theorem holds_of_middle_bounds (hmid : Row5.MiddleBounds) :
    (⟨420, 21 / 50, 71 / 168, 5 / 11, -1 / 11⟩ : MiddleRow).Holds :=
  holds_of_middle_and_shallow_bounds hmid shallowBounds

end Erdos361.Row23
