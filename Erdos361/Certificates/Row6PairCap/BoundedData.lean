module

public import Erdos361.Certificates.Row6PairCap.BoundedData0
public import Erdos361.Certificates.Row6PairCap.BoundedData1
public import Erdos361.Certificates.Row6PairCap.BoundedData2
public import Erdos361.Certificates.Row6PairCap.BoundedData3
public import Erdos361.Certificates.Row6PairCap.BoundedData4

/-! # Row 6 bounded-order rank cover (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

/-- All bounded orders, in increasing order. -/
def indices : List Index := indices0 ++ indices1 ++ indices2 ++ indices3 ++ indices4

/-- The rank data covers every allowed bounded order. -/
theorem indices_e : indices.map Index.e = indexRange := by decide +kernel

/-- All the bounded orders pass. -/
theorem indices_ok : indices.all (indexOK ⟨1, 24⟩ ⟨149, 319⟩) = true := by
  simp [indices, List.all_append, indices0_ok, indices1_ok, indices2_ok, indices3_ok, indices4_ok]

end Erdos361.Certificates.Row6PairCap
