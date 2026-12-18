module

public import Erdos361.Certificates.T4Receivers.PairCensus

/-! # Split the largest root branch by its second positive label -/

@[expose] public section

namespace Erdos361.Certificates.T4Receivers

/-- Enumerate one range of next labels from a fixed search state. -/
def branchSlice (e left first len : ℕ) (state : SumState) : List ℕ :=
  (List.range' first len).flatMap fun r =>
    let updated := addLabel e r state
    if keep e updated then searchSumSupports e left (r + 1) updated else []

/-- Adjacent ranges cover their concatenated branch. -/
theorem branchSlice_append (e left first m n : ℕ) (state : SumState) :
    branchSlice e left first (m + n) state =
      branchSlice e left first m state ++ branchSlice e left (first + m) n state := by
  unfold branchSlice
  rw [← List.flatMap_append, List.range'_append_1]

/-- A surviving root branch has exactly one initial extension. -/
theorem rootSlice_single (e left r : ℕ) (h : keep e (addLabel e r initial) = true) :
    rootSlice e left r 1 = searchSumSupports e left (r + 1) (addLabel e r initial) := by
  change ([r] : List ℕ).flatMap (fun r =>
    if keep e (addLabel e r initial) then searchSumSupports e left (r + 1) (addLabel e r initial)
    else []) = _
  simp [h]

end Erdos361.Certificates.T4Receivers
