module

public import Erdos361.Certificates.Row0Doubled.BoundedData0
public import Erdos361.Certificates.Row0Doubled.BoundedData1
public import Erdos361.Certificates.Row0Doubled.BoundedData2
public import Erdos361.Certificates.Row0Doubled.BoundedData3

/-! # Bounded doubled-cap rank cover (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row0Doubled

/-- All bounded orders, in increasing order. -/
def indices : List Index := indices0 ++ indices1 ++ indices2 ++ indices3

/-- The rank data covers every allowed bounded order. -/
theorem indices_e : indices.map Index.e = indexRange := by decide +kernel

/-- All the bounded orders pass. -/
theorem indices_ok : indices.all (indexOK ⟨0, 0⟩ ⟨7, 14⟩) = true := by
  simp [indices, List.all_append, indices0_ok, indices1_ok, indices2_ok, indices3_ok]

end Erdos361.Certificates.Row0Doubled
