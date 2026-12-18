module

public import Erdos361.Certificates.T4Receivers.PairData.Deep51Part0
public import Erdos361.Certificates.T4Receivers.PairData.Deep51Part1
public import Erdos361.Certificates.T4Receivers.PairData.Deep51Part2
public import Erdos361.Certificates.T4Receivers.PairData.Deep51Part3

/-! # Generated receiver pair census -/

@[expose] public section

namespace Erdos361.Certificates.T4Receivers

/-- Exhaust the first two root branches at order 51 via the second labels. -/
theorem rootSlice51_0 : rootSlice 51 11 1 2 = [72654221086885, 72654225281157, 23101023726085] := by
  have hfirst : rootSlice 51 11 1 1 = [] := by decide +kernel
  have hkeep : keep 51 (addLabel 51 2 initial) = true := by decide +kernel
  calc
    _ = rootSlice 51 11 2 1 := by
      rw [rootSlice_append 51 11 1 1 1, hfirst, List.nil_append]
    _ = searchSumSupports 51 11 3 (addLabel 51 2 initial) :=
      rootSlice_single 51 11 2 hkeep
    _ = _ := by
      change branchSlice 51 10 3 38 (addLabel 51 2 initial) = _
      simp only [branchSlice_append 51 10 3 2 36 (addLabel 51 2 initial),
        branchSlice_append 51 10 5 3 33 (addLabel 51 2 initial),
        branchSlice_append 51 10 8 5 28 (addLabel 51 2 initial),
        deepSlice51_0, deepSlice51_1, deepSlice51_2, deepSlice51_3,
        Nat.reduceAdd, List.nil_append, List.cons_append]

end Erdos361.Certificates.T4Receivers
