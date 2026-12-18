module

public import Erdos361.Certificates.LiteralConductor.Case27_3Level7

/-! # Complete literal conductor check at order 27 and target 3

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The levels at order 27 and target 3. -/
def levelsCase27_3 : ℕ → List (List ℕ)
  | 0 => supportsCase27_3Level0
  | 1 => supportsCase27_3Level1
  | 2 => supportsCase27_3Level2
  | 3 => supportsCase27_3Level3
  | 4 => supportsCase27_3Level4
  | 5 => supportsCase27_3Level5
  | 6 => supportsCase27_3Level6
  | 7 => supportsCase27_3Level7
  | _ => []

/-- The duals at order 27 and target 3. -/
def dualsCase27_3 : ℕ → List Cert
  | 0 => certsCase27_3Level0
  | 1 => certsCase27_3Level1
  | 2 => certsCase27_3Level2
  | 3 => certsCase27_3Level3
  | 4 => certsCase27_3Level4
  | 5 => certsCase27_3Level5
  | 6 => certsCase27_3Level6
  | 7 => certsCase27_3Level7
  | _ => []

/-- The support enumeration is closed and all width certificates pass. -/
theorem checkedCase27_3 : CheckedCase 27 3 levelsCase27_3 dualsCase27_3 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro k
    match k with
    | 0 => exact growCase27_3Level0
    | 1 => exact growCase27_3Level1
    | 2 => exact growCase27_3Level2
    | 3 => exact growCase27_3Level3
    | 4 => exact growCase27_3Level4
    | 5 => exact growCase27_3Level5
    | 6 => exact growCase27_3Level6
    | 7 => exact growCase27_3Level7
    | _ + 8 => rfl
  · intro k
    match k with
    | 0 => exact coverCase27_3Level0
    | 1 => exact coverCase27_3Level1
    | 2 => exact coverCase27_3Level2
    | 3 => exact coverCase27_3Level3
    | 4 => exact coverCase27_3Level4
    | 5 => exact coverCase27_3Level5
    | 6 => exact coverCase27_3Level6
    | 7 => exact coverCase27_3Level7
    | _ + 8 => rfl
  · intro k
    match k with
    | 0 => exact dualsCase27_3Level0
    | 1 => exact dualsCase27_3Level1
    | 2 => exact dualsCase27_3Level2
    | 3 => exact dualsCase27_3Level3
    | 4 => exact dualsCase27_3Level4
    | 5 => exact dualsCase27_3Level5
    | 6 => exact dualsCase27_3Level6
    | 7 => exact dualsCase27_3Level7
    | _ + 8 => rfl

end Erdos361.Certificates.LiteralConductor
