module

public import Erdos361.Certificates.LiteralConductor.Case16_8Level4

/-! # Complete literal conductor check at order 16 and target 8

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The levels at order 16 and target 8. -/
def levelsCase16_8 : ℕ → List (List ℕ)
  | 0 => supportsCase16_8Level0
  | 1 => supportsCase16_8Level1
  | 2 => supportsCase16_8Level2
  | 3 => supportsCase16_8Level3
  | 4 => supportsCase16_8Level4
  | _ => []

/-- The duals at order 16 and target 8. -/
def dualsCase16_8 : ℕ → List Cert
  | 0 => certsCase16_8Level0
  | 1 => certsCase16_8Level1
  | 2 => certsCase16_8Level2
  | 3 => certsCase16_8Level3
  | 4 => certsCase16_8Level4
  | _ => []

/-- The support enumeration is closed and all width certificates pass. -/
theorem checkedCase16_8 : CheckedCase 16 8 levelsCase16_8 dualsCase16_8 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro k
    match k with
    | 0 => exact growCase16_8Level0
    | 1 => exact growCase16_8Level1
    | 2 => exact growCase16_8Level2
    | 3 => exact growCase16_8Level3
    | 4 => exact growCase16_8Level4
    | _ + 5 => rfl
  · intro k
    match k with
    | 0 => exact coverCase16_8Level0
    | 1 => exact coverCase16_8Level1
    | 2 => exact coverCase16_8Level2
    | 3 => exact coverCase16_8Level3
    | 4 => exact coverCase16_8Level4
    | _ + 5 => rfl
  · intro k
    match k with
    | 0 => exact dualsCase16_8Level0
    | 1 => exact dualsCase16_8Level1
    | 2 => exact dualsCase16_8Level2
    | 3 => exact dualsCase16_8Level3
    | 4 => exact dualsCase16_8Level4
    | _ + 5 => rfl

end Erdos361.Certificates.LiteralConductor
