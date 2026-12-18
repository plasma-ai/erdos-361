module

public import Erdos361.Certificates.T4Receivers.PairData.Order39Part0
public import Erdos361.Certificates.T4Receivers.PairData.Order39Part1
public import Erdos361.Certificates.T4Receivers.PairData.Order39Part2
public import Erdos361.Certificates.T4Receivers.PairData.Order39Part3
public import Erdos361.Certificates.T4Receivers.PairData.Order39Part4
public import Erdos361.Certificates.T4Receivers.PairData.Expand39Part0
public import Erdos361.Certificates.T4Receivers.PairData.Expand39Part1
public import Erdos361.Certificates.T4Receivers.PairData.Expand39Part2
public import Erdos361.Certificates.T4Receivers.PairData.Expand39Part3

/-! # Generated receiver pair census -/

@[expose] public section

namespace Erdos361.Certificates.T4Receivers

/-- The exhaustively enumerated mixed-sum supports at order 39. -/
def sumSupports39 : List ℕ :=
    [182536111445, 137791318037, 17737846949, 137791449093, 36578796081, 77385966737, 73589328017, 36793553169, 26050955361, 36578927137, 77386097793, 515398107137]

/-- The split root enumeration returns the certified list at order 39. -/
theorem searchSumSupports39 : searchSumSupports 39 9 1 initial =
    sumSupports39 := by
  change rootSlice 39 8 1 30 = _
  simp only [rootSlice_append 39 8 1 6 24,
    rootSlice_append 39 8 7 6 18,
    rootSlice_append 39 8 13 6 12,
    rootSlice_append 39 8 19 6 6,
    rootSlice39_0, rootSlice39_1, rootSlice39_2, rootSlice39_3, rootSlice39_4, sumSupports39,
    Nat.reduceAdd, List.nil_append, List.cons_append]

/-- Each enumerated sum support passes the pair census at order 39. -/
theorem checkPairs39 : sumSupports39.all (fun c =>
    checkPairs 39 11 10 c rawPairs39) = true := by
  change ([182536111445, 137791318037, 17737846949] ++
    [137791449093, 36578796081, 77385966737] ++
    [73589328017, 36793553169, 26050955361] ++
    [36578927137, 77386097793, 515398107137]).all (fun c =>
    checkPairs 39 11 10 c rawPairs39) = true
  simp only [List.all_append, expandSlice39_0, expandSlice39_1, expandSlice39_2, expandSlice39_3, Bool.true_and]

end Erdos361.Certificates.T4Receivers
