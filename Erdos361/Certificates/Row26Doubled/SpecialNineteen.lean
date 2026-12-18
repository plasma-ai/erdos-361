module

public import Erdos361.Certificates.Row26Doubled.SpecialData

/-! # Row 26 doubled gate: order nineteen (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row26Doubled

theorem special_ok_19_rest :
    checkRests 19 1 (specialLeaf specialWords specialReflected 19 1)
      (List.sublistsLen 8 (List.range' 3 16)) =
      true := by
  decide +kernel

theorem special_ok_19_two :
    checkRests 19 1 (specialLeaf specialWords specialReflected 19 1)
      ((List.sublistsLen 7 (List.range' 3 16)).map (List.cons 2)) =
      true := by
  decide +kernel

theorem special_ok_19_one :
    checkRests 19 1 (specialLeaf specialWords specialReflected 19 1)
      ((List.sublistsLen 7 (List.range' 3 16)).map (List.cons 1)) =
      true := by
  decide +kernel

theorem special_ok_19_one_two :
    checkRests 19 1 (specialLeaf specialWords specialReflected 19 1)
      (((List.sublistsLen 6 (List.range' 3 16)).map (List.cons 2)).map (List.cons 1)) =
      true := by
  decide +kernel

/-- The census at order 19, target 1. -/
theorem special_ok_19_1 :
    checkSpecialWith 19 1 (specialLeaf specialWords specialReflected 19 1) = true := by
  have hrange : List.range' 1 (19 - 1) = 1 :: 2 :: List.range' 3 16 := rfl
  unfold checkSpecialWith
  rw [show (19 - 3) / 2 = 7 + 1 from rfl, hrange, List.sublistsLen_succ_cons,
    List.sublistsLen_succ_cons, List.sublistsLen_succ_cons, List.map_append,
    checkRests_append, checkRests_append, checkRests_append]
  simp only [Nat.reduceAdd, Bool.and_self,
    special_ok_19_rest, special_ok_19_two, special_ok_19_one, special_ok_19_one_two]

end Erdos361.Certificates.Row26Doubled
