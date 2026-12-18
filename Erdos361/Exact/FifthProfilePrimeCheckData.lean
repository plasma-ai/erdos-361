module

public import Erdos361.Certificates.LowBandsDense.Band5Transport.Supports

/-! # Prime supports at the fifth-band interval bound -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The remaining support and donor possibilities, with target normalized to one. -/
def FifthPrimeSurvivor (p : ℕ) (A : List ℕ) (r : ℕ) : Prop :=
  (p = 11 ∧ ((A = [0, 9, 10] ∧ (r = 0 ∨ r = 10)) ∨
    (A = [0, 8, 9, 10] ∧ r = 0) ∨ (A = [0, 1, 2, 3] ∧ r = 1) ∨
    (A = [0, 1, 4, 8] ∧ r = 8) ∨ (A = [0, 5, 7, 9] ∧ r = 5))) ∨
  (p = 13 ∧ (A = [0, 11, 12] ∨
    (A = [0, 10, 11, 12] ∧ r = 0) ∨ (A = [0, 1, 2, 3] ∧ r = 1) ∨
    (A = [0, 1, 5, 9] ∧ r = 5) ∨ (A = [0, 3, 8, 11] ∧ r = 11)))

instance (p : ℕ) (A : List ℕ) (r : ℕ) : Decidable (FifthPrimeSurvivor p A r) := by
  unfold FifthPrimeSurvivor
  infer_instance

end Erdos361.Reciprocal
