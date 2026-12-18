module

public import Erdos361.Certificates.LiteralConductor.Case24_12Level8

/-! # Complete literal conductor check at order 24 and target 12

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The levels at order 24 and target 12. -/
def levelsCase24_12 : ℕ → List (List ℕ)
  | 0 => supportsCase24_12Level0
  | 1 => supportsCase24_12Level1
  | 2 => supportsCase24_12Level2
  | 3 => supportsCase24_12Level3
  | 4 => supportsCase24_12Level4
  | 5 => supportsCase24_12Level5
  | 6 => supportsCase24_12Level6
  | 7 => supportsCase24_12Level7
  | 8 => supportsCase24_12Level8
  | _ => []

/-- The duals at order 24 and target 12. -/
def dualsCase24_12 : ℕ → List Cert
  | 0 => certsCase24_12Level0
  | 1 => certsCase24_12Level1
  | 2 => certsCase24_12Level2
  | 3 => certsCase24_12Level3
  | 4 => certsCase24_12Level4
  | 5 => certsCase24_12Level5
  | 6 => certsCase24_12Level6
  | 7 => certsCase24_12Level7
  | 8 => certsCase24_12Level8
  | _ => []

/-- The support enumeration is closed and all width certificates pass. -/
theorem checkedCase24_12 : CheckedCase 24 12 levelsCase24_12 dualsCase24_12 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro k
    match k with
    | 0 => exact growCase24_12Level0
    | 1 => exact growCase24_12Level1
    | 2 => exact growCase24_12Level2
    | 3 => exact growCase24_12Level3
    | 4 => exact growCase24_12Level4
    | 5 => exact growCase24_12Level5
    | 6 => exact growCase24_12Level6
    | 7 => exact growCase24_12Level7
    | 8 => exact growCase24_12Level8
    | _ + 9 => rfl
  · intro k
    match k with
    | 0 => exact coverCase24_12Level0
    | 1 => exact coverCase24_12Level1
    | 2 => exact coverCase24_12Level2
    | 3 => exact coverCase24_12Level3
    | 4 => exact coverCase24_12Level4
    | 5 => exact coverCase24_12Level5
    | 6 => exact coverCase24_12Level6
    | 7 => exact coverCase24_12Level7
    | 8 => exact coverCase24_12Level8
    | _ + 9 => rfl
  · intro k
    match k with
    | 0 => exact dualsCase24_12Level0
    | 1 => exact dualsCase24_12Level1
    | 2 => exact dualsCase24_12Level2
    | 3 => exact dualsCase24_12Level3
    | 4 => exact dualsCase24_12Level4
    | 5 => exact dualsCase24_12Level5
    | 6 => exact dualsCase24_12Level6
    | 7 => exact dualsCase24_12Level7
    | 8 => exact dualsCase24_12Level8
    | _ + 9 => rfl

end Erdos361.Certificates.LiteralConductor
