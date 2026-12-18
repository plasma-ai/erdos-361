module

public import Erdos361.Certificates.Row3Rank.Indices0
public import Erdos361.Certificates.Row3Rank.Indices1
public import Erdos361.Certificates.Row3Rank.Indices2
public import Erdos361.Certificates.Row3Rank.Indices3
public import Erdos361.Certificates.Row3Rank.Indices4
public import Erdos361.Certificates.Row3Rank.Indices5

/-!
# Indices of the doubled-pair rank bound

The 231 odd indices `17 ≤ e ≤ 511` with `e ∤ 15015`, each
with its least pair sum `Q₀` and the least arity of each rank, in 6 parts.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.Row3Rank

/-- The indices of the finite range, each with `Q₀` and the arity of each rank. -/
def indices : List Index := indices0 ++ indices1 ++ indices2 ++ indices3 ++ indices4 ++ indices5

/-- The indices are those of `Kernel.indexRange`. -/
theorem indices_e : indices.map Index.e = Kernel.indexRange := by decide +kernel

/-- Every index passes with the bound `9159079/168300000`. -/
theorem indices_ok : indices.all (indexOK 9159079 168300000) = true := by
  simp only [indices, List.all_append, indices0_ok, indices1_ok, indices2_ok, indices3_ok,
    indices4_ok, indices5_ok, Bool.and_self]

end Erdos361.Certificates.Row3Rank
