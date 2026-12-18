module

public import Erdos361.Certificates.Row3Supports.Small
public import Erdos361.Certificates.Row3Supports.Nine
public import Erdos361.Certificates.Row3Supports.Nine56

/-! # Generated list of the support cases of the power caps of row 3 -/

@[expose] public section

namespace Erdos361.Certificates.Row3Supports

/-- The support cases, in the order of `keys`. -/
def allCases : List Case := [case6_9, case6_16, case6_17, case6_23, case6_27, case6_29, case7_9,
    case7_16, case7_17, case7_18, case7_19, case7_23, case7_24, case7_37, case8_19, case8_23,
    case9_16, case9_17, case9_25, case9_29, case9_38, case9_47, case9_56]

theorem allCases_keys : allCases.map (fun c => (c.h, c.e, c.j)) = keys := by decide +kernel

theorem allCases_ok : ∀ c ∈ allCases,
    caseOK c = true ∧ ∀ k ∈ c.chunks, chunkOK c.h c.e c.j k = true := by
  intro c hc
  simp only [allCases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨case6_9_ok, case6_9_chunks⟩, ⟨case6_16_ok, case6_16_chunks⟩,
    ⟨case6_17_ok, case6_17_chunks⟩, ⟨case6_23_ok, case6_23_chunks⟩, ⟨case6_27_ok, case6_27_chunks⟩,
    ⟨case6_29_ok, case6_29_chunks⟩, ⟨case7_9_ok, case7_9_chunks⟩, ⟨case7_16_ok, case7_16_chunks⟩,
    ⟨case7_17_ok, case7_17_chunks⟩, ⟨case7_18_ok, case7_18_chunks⟩, ⟨case7_19_ok, case7_19_chunks⟩,
    ⟨case7_23_ok, case7_23_chunks⟩, ⟨case7_24_ok, case7_24_chunks⟩, ⟨case7_37_ok, case7_37_chunks⟩,
    ⟨case8_19_ok, case8_19_chunks⟩, ⟨case8_23_ok, case8_23_chunks⟩, ⟨case9_16_ok, case9_16_chunks⟩,
    ⟨case9_17_ok, case9_17_chunks⟩, ⟨case9_25_ok, case9_25_chunks⟩, ⟨case9_29_ok, case9_29_chunks⟩,
    ⟨case9_38_ok, case9_38_chunks⟩, ⟨case9_47_ok, case9_47_chunks⟩, ⟨case9_56_ok, case9_56_chunks⟩]

end Erdos361.Certificates.Row3Supports
