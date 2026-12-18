module

public import Erdos361.Certificates.LiteralConductor.Case16_4Level5

/-! # Complete literal conductor check at order 16 and target 4

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The levels at order 16 and target 4. -/
def levelsCase16_4 : ℕ → List (List ℕ)
  | 0 => supportsCase16_4Level0
  | 1 => supportsCase16_4Level1
  | 2 => supportsCase16_4Level2
  | 3 => supportsCase16_4Level3
  | 4 => supportsCase16_4Level4
  | 5 => supportsCase16_4Level5
  | _ => []

/-- The duals at order 16 and target 4. -/
def dualsCase16_4 : ℕ → List Cert
  | 0 => certsCase16_4Level0
  | 1 => certsCase16_4Level1
  | 2 => certsCase16_4Level2
  | 3 => certsCase16_4Level3
  | 4 => certsCase16_4Level4
  | 5 => certsCase16_4Level5
  | _ => []

/-- The support enumeration is closed and all width certificates pass. -/
theorem checkedCase16_4 : CheckedCase 16 4 levelsCase16_4 dualsCase16_4 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro k
    match k with
    | 0 => exact growCase16_4Level0
    | 1 => exact growCase16_4Level1
    | 2 => exact growCase16_4Level2
    | 3 => exact growCase16_4Level3
    | 4 => exact growCase16_4Level4
    | 5 => exact growCase16_4Level5
    | _ + 6 => rfl
  · intro k
    match k with
    | 0 => exact coverCase16_4Level0
    | 1 => exact coverCase16_4Level1
    | 2 => exact coverCase16_4Level2
    | 3 => exact coverCase16_4Level3
    | 4 => exact coverCase16_4Level4
    | 5 => exact coverCase16_4Level5
    | _ + 6 => rfl
  · intro k
    match k with
    | 0 => exact dualsCase16_4Level0
    | 1 => exact dualsCase16_4Level1
    | 2 => exact dualsCase16_4Level2
    | 3 => exact dualsCase16_4Level3
    | 4 => exact dualsCase16_4Level4
    | 5 => exact dualsCase16_4Level5
    | _ + 6 => rfl

end Erdos361.Certificates.LiteralConductor
