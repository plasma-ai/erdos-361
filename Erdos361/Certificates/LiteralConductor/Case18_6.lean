module

public import Erdos361.Certificates.LiteralConductor.Case18_6Level5

/-! # Complete literal conductor check at order 18 and target 6

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The levels at order 18 and target 6. -/
def levelsCase18_6 : ℕ → List (List ℕ)
  | 0 => supportsCase18_6Level0
  | 1 => supportsCase18_6Level1
  | 2 => supportsCase18_6Level2
  | 3 => supportsCase18_6Level3
  | 4 => supportsCase18_6Level4
  | 5 => supportsCase18_6Level5
  | _ => []

/-- The duals at order 18 and target 6. -/
def dualsCase18_6 : ℕ → List Cert
  | 0 => certsCase18_6Level0
  | 1 => certsCase18_6Level1
  | 2 => certsCase18_6Level2
  | 3 => certsCase18_6Level3
  | 4 => certsCase18_6Level4
  | 5 => certsCase18_6Level5
  | _ => []

/-- The support enumeration is closed and all width certificates pass. -/
theorem checkedCase18_6 : CheckedCase 18 6 levelsCase18_6 dualsCase18_6 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro k
    match k with
    | 0 => exact growCase18_6Level0
    | 1 => exact growCase18_6Level1
    | 2 => exact growCase18_6Level2
    | 3 => exact growCase18_6Level3
    | 4 => exact growCase18_6Level4
    | 5 => exact growCase18_6Level5
    | _ + 6 => rfl
  · intro k
    match k with
    | 0 => exact coverCase18_6Level0
    | 1 => exact coverCase18_6Level1
    | 2 => exact coverCase18_6Level2
    | 3 => exact coverCase18_6Level3
    | 4 => exact coverCase18_6Level4
    | 5 => exact coverCase18_6Level5
    | _ + 6 => rfl
  · intro k
    match k with
    | 0 => exact dualsCase18_6Level0
    | 1 => exact dualsCase18_6Level1
    | 2 => exact dualsCase18_6Level2
    | 3 => exact dualsCase18_6Level3
    | 4 => exact dualsCase18_6Level4
    | 5 => exact dualsCase18_6Level5
    | _ + 6 => rfl

end Erdos361.Certificates.LiteralConductor
