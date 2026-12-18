module

public import Erdos361.Certificates.Cert6D.BoundedData0
public import Erdos361.Certificates.Cert6D.BoundedData1
public import Erdos361.Certificates.Cert6D.BoundedData2
public import Erdos361.Certificates.Cert6D.BoundedData3
public import Erdos361.Certificates.Cert6D.BoundedData4
public import Erdos361.Certificates.Cert6D.BoundedData5

/-! # Bounded rank cover (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Cert6D

/-- All bounded orders, in increasing order. -/
def indices : List Index := indices0 ++ indices1 ++ indices2 ++ indices3 ++ indices4 ++ indices5

/-- The rank data covers every allowed bounded order. -/
theorem indices_e : indices.map Index.e = indexRange := by decide +kernel

/-- All the bounded orders pass at cell `K1`. -/
theorem indices_ok_k1 : indices.all (indexOK ⟨1681, 405404⟩ ⟨9, 19⟩) = true := by
  simp [indices, List.all_append, indices0_ok_k1, indices1_ok_k1, indices2_ok_k1, indices3_ok_k1, indices4_ok_k1, indices5_ok_k1]

/-- All the bounded orders pass at cell `K2`. -/
theorem indices_ok_k2 : indices.all (indexOK ⟨1, 99⟩ ⟨9, 19⟩) = true := by
  simp [indices, List.all_append, indices0_ok_k2, indices1_ok_k2, indices2_ok_k2, indices3_ok_k2, indices4_ok_k2, indices5_ok_k2]

/-- All the bounded orders pass at cell `K3`. -/
theorem indices_ok_k3 : indices.all (indexOK ⟨1, 49⟩ ⟨91, 199⟩) = true := by
  simp [indices, List.all_append, indices0_ok_k3, indices1_ok_k3, indices2_ok_k3, indices3_ok_k3, indices4_ok_k3, indices5_ok_k3]

/-- All the bounded orders pass at cell `K4`. -/
theorem indices_ok_k4 : indices.all (indexOK ⟨3, 99⟩ ⟨91, 199⟩) = true := by
  simp [indices, List.all_append, indices0_ok_k4, indices1_ok_k4, indices2_ok_k4, indices3_ok_k4, indices4_ok_k4, indices5_ok_k4]

end Erdos361.Certificates.Cert6D
