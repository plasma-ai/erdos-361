module

public import Erdos361.Certificates.LiteralConductor.Case25_5Level7

/-! # Complete literal conductor check at order 25 and target 5

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The levels at order 25 and target 5. -/
def levelsCase25_5 : ℕ → List (List ℕ)
  | 0 => supportsCase25_5Level0
  | 1 => supportsCase25_5Level1
  | 2 => supportsCase25_5Level2
  | 3 => supportsCase25_5Level3
  | 4 => supportsCase25_5Level4
  | 5 => supportsCase25_5Level5
  | 6 => supportsCase25_5Level6
  | 7 => supportsCase25_5Level7
  | _ => []

/-- The duals at order 25 and target 5. -/
def dualsCase25_5 : ℕ → List Cert
  | 0 => certsCase25_5Level0
  | 1 => certsCase25_5Level1
  | 2 => certsCase25_5Level2
  | 3 => certsCase25_5Level3
  | 4 => certsCase25_5Level4
  | 5 => certsCase25_5Level5
  | 6 => certsCase25_5Level6
  | 7 => certsCase25_5Level7
  | _ => []

/-- The support enumeration is closed and all width certificates pass. -/
theorem checkedCase25_5 : CheckedCase 25 5 levelsCase25_5 dualsCase25_5 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro k
    match k with
    | 0 => exact growCase25_5Level0
    | 1 => exact growCase25_5Level1
    | 2 => exact growCase25_5Level2
    | 3 => exact growCase25_5Level3
    | 4 => exact growCase25_5Level4
    | 5 => exact growCase25_5Level5
    | 6 => exact growCase25_5Level6
    | 7 => exact growCase25_5Level7
    | _ + 8 => rfl
  · intro k
    match k with
    | 0 => exact coverCase25_5Level0
    | 1 => exact coverCase25_5Level1
    | 2 => exact coverCase25_5Level2
    | 3 => exact coverCase25_5Level3
    | 4 => exact coverCase25_5Level4
    | 5 => exact coverCase25_5Level5
    | 6 => exact coverCase25_5Level6
    | 7 => exact coverCase25_5Level7
    | _ + 8 => rfl
  · intro k
    match k with
    | 0 => exact dualsCase25_5Level0
    | 1 => exact dualsCase25_5Level1
    | 2 => exact dualsCase25_5Level2
    | 3 => exact dualsCase25_5Level3
    | 4 => exact dualsCase25_5Level4
    | 5 => exact dualsCase25_5Level5
    | 6 => exact dualsCase25_5Level6
    | 7 => exact dualsCase25_5Level7
    | _ + 8 => rfl

end Erdos361.Certificates.LiteralConductor
