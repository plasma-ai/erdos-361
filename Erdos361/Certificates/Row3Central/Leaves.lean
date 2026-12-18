module

public import Erdos361.Certificates.Row3Central.Data0
public import Erdos361.Certificates.Row3Central.Data1

/-! # Generated list of the leaves of the central grid of row 3 -/

@[expose] public section

namespace Erdos361.Certificates.Row3Central

/-- The leaves, in order of their scale cells. -/
def leaves : List Leaf := [
  leaf0, leaf1, leaf2, leaf3, leaf4, leaf5, leaf6, leaf7, leaf8, leaf9,
  leaf10, leaf11, leaf12, leaf13, leaf14, leaf15, leaf16, leaf17, leaf18, leaf19,
  leaf20, leaf21, leaf22, leaf23, leaf24, leaf25, leaf26, leaf27, leaf28, leaf29,
  leaf30, leaf31, leaf32, leaf33, leaf34, leaf35, leaf36, leaf37, leaf38, leaf39,
  leaf40, leaf41, leaf42, leaf43, leaf44, leaf45, leaf46, leaf47, leaf48, leaf49]

theorem leaves_ok : ∀ L ∈ leaves, leafOK L = true :=
  List.forall_mem_cons.mpr ⟨leaf0_ok,
  List.forall_mem_cons.mpr ⟨leaf1_ok,
  List.forall_mem_cons.mpr ⟨leaf2_ok,
  List.forall_mem_cons.mpr ⟨leaf3_ok,
  List.forall_mem_cons.mpr ⟨leaf4_ok,
  List.forall_mem_cons.mpr ⟨leaf5_ok,
  List.forall_mem_cons.mpr ⟨leaf6_ok,
  List.forall_mem_cons.mpr ⟨leaf7_ok,
  List.forall_mem_cons.mpr ⟨leaf8_ok,
  List.forall_mem_cons.mpr ⟨leaf9_ok,
  List.forall_mem_cons.mpr ⟨leaf10_ok,
  List.forall_mem_cons.mpr ⟨leaf11_ok,
  List.forall_mem_cons.mpr ⟨leaf12_ok,
  List.forall_mem_cons.mpr ⟨leaf13_ok,
  List.forall_mem_cons.mpr ⟨leaf14_ok,
  List.forall_mem_cons.mpr ⟨leaf15_ok,
  List.forall_mem_cons.mpr ⟨leaf16_ok,
  List.forall_mem_cons.mpr ⟨leaf17_ok,
  List.forall_mem_cons.mpr ⟨leaf18_ok,
  List.forall_mem_cons.mpr ⟨leaf19_ok,
  List.forall_mem_cons.mpr ⟨leaf20_ok,
  List.forall_mem_cons.mpr ⟨leaf21_ok,
  List.forall_mem_cons.mpr ⟨leaf22_ok,
  List.forall_mem_cons.mpr ⟨leaf23_ok,
  List.forall_mem_cons.mpr ⟨leaf24_ok,
  List.forall_mem_cons.mpr ⟨leaf25_ok,
  List.forall_mem_cons.mpr ⟨leaf26_ok,
  List.forall_mem_cons.mpr ⟨leaf27_ok,
  List.forall_mem_cons.mpr ⟨leaf28_ok,
  List.forall_mem_cons.mpr ⟨leaf29_ok,
  List.forall_mem_cons.mpr ⟨leaf30_ok,
  List.forall_mem_cons.mpr ⟨leaf31_ok,
  List.forall_mem_cons.mpr ⟨leaf32_ok,
  List.forall_mem_cons.mpr ⟨leaf33_ok,
  List.forall_mem_cons.mpr ⟨leaf34_ok,
  List.forall_mem_cons.mpr ⟨leaf35_ok,
  List.forall_mem_cons.mpr ⟨leaf36_ok,
  List.forall_mem_cons.mpr ⟨leaf37_ok,
  List.forall_mem_cons.mpr ⟨leaf38_ok,
  List.forall_mem_cons.mpr ⟨leaf39_ok,
  List.forall_mem_cons.mpr ⟨leaf40_ok,
  List.forall_mem_cons.mpr ⟨leaf41_ok,
  List.forall_mem_cons.mpr ⟨leaf42_ok,
  List.forall_mem_cons.mpr ⟨leaf43_ok,
  List.forall_mem_cons.mpr ⟨leaf44_ok,
  List.forall_mem_cons.mpr ⟨leaf45_ok,
  List.forall_mem_cons.mpr ⟨leaf46_ok,
  List.forall_mem_cons.mpr ⟨leaf47_ok,
  List.forall_mem_cons.mpr ⟨leaf48_ok,
  List.forall_mem_cons.mpr ⟨leaf49_ok,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem chain_ok : chainOK ⟨91, 1649⟩ ⟨67, 1099⟩ leaves = true := by decide +kernel

end Erdos361.Certificates.Row3Central
