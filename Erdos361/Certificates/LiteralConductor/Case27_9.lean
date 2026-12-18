module

public import Erdos361.Certificates.LiteralConductor.Case27_9Level7

/-! # Complete literal conductor check at order 27 and target 9

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The levels at order 27 and target 9. -/
def levelsCase27_9 : ℕ → List (List ℕ)
  | 0 => supportsCase27_9Level0
  | 1 => supportsCase27_9Level1
  | 2 => supportsCase27_9Level2
  | 3 => supportsCase27_9Level3
  | 4 => supportsCase27_9Level4
  | 5 => supportsCase27_9Level5
  | 6 => supportsCase27_9Level6
  | 7 => supportsCase27_9Level7
  | _ => []

/-- The duals at order 27 and target 9. -/
def dualsCase27_9 : ℕ → List Cert
  | 0 => certsCase27_9Level0
  | 1 => certsCase27_9Level1
  | 2 => certsCase27_9Level2
  | 3 => certsCase27_9Level3
  | 4 => certsCase27_9Level4
  | 5 => certsCase27_9Level5
  | 6 => certsCase27_9Level6
  | 7 => certsCase27_9Level7
  | _ => []

/-- The support enumeration is closed and all width certificates pass. -/
theorem checkedCase27_9 : CheckedCase 27 9 levelsCase27_9 dualsCase27_9 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro k
    match k with
    | 0 => exact growCase27_9Level0
    | 1 => exact growCase27_9Level1
    | 2 => exact growCase27_9Level2
    | 3 => exact growCase27_9Level3
    | 4 => exact growCase27_9Level4
    | 5 => exact growCase27_9Level5
    | 6 => exact growCase27_9Level6
    | 7 => exact growCase27_9Level7
    | _ + 8 => rfl
  · intro k
    match k with
    | 0 => exact coverCase27_9Level0
    | 1 => exact coverCase27_9Level1
    | 2 => exact coverCase27_9Level2
    | 3 => exact coverCase27_9Level3
    | 4 => exact coverCase27_9Level4
    | 5 => exact coverCase27_9Level5
    | 6 => exact coverCase27_9Level6
    | 7 => exact coverCase27_9Level7
    | _ + 8 => rfl
  · intro k
    match k with
    | 0 => exact dualsCase27_9Level0
    | 1 => exact dualsCase27_9Level1
    | 2 => exact dualsCase27_9Level2
    | 3 => exact dualsCase27_9Level3
    | 4 => exact dualsCase27_9Level4
    | 5 => exact dualsCase27_9Level5
    | 6 => exact dualsCase27_9Level6
    | 7 => exact dualsCase27_9Level7
    | _ + 8 => rfl

end Erdos361.Certificates.LiteralConductor
