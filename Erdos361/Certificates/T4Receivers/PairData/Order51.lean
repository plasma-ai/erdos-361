module

public import Erdos361.Certificates.T4Receivers.PairData.Order51Part0
public import Erdos361.Certificates.T4Receivers.PairData.Order51Part1
public import Erdos361.Certificates.T4Receivers.PairData.Order51Part2
public import Erdos361.Certificates.T4Receivers.PairData.Order51Part3
public import Erdos361.Certificates.T4Receivers.PairData.Order51Part4
public import Erdos361.Certificates.T4Receivers.PairData.Order51Part5
public import Erdos361.Certificates.T4Receivers.PairData.Order51Part6
public import Erdos361.Certificates.T4Receivers.PairData.Order51Part7
public import Erdos361.Certificates.T4Receivers.PairData.Order51Part8
public import Erdos361.Certificates.T4Receivers.PairData.Order51Part9
public import Erdos361.Certificates.T4Receivers.PairData.Order51Part10
public import Erdos361.Certificates.T4Receivers.PairData.Expand51Part0
public import Erdos361.Certificates.T4Receivers.PairData.Expand51Part1
public import Erdos361.Certificates.T4Receivers.PairData.Expand51Part2
public import Erdos361.Certificates.T4Receivers.PairData.Expand51Part3
public import Erdos361.Certificates.T4Receivers.PairData.Expand51Part4
public import Erdos361.Certificates.T4Receivers.PairData.Expand51Part5
public import Erdos361.Certificates.T4Receivers.PairData.Expand51Part6
public import Erdos361.Certificates.T4Receivers.PairData.Expand51Part7
public import Erdos361.Certificates.T4Receivers.PairData.Expand51Part8
public import Erdos361.Certificates.T4Receivers.PairData.Expand51Part9
public import Erdos361.Certificates.T4Receivers.PairData.Expand51Part10
public import Erdos361.Certificates.T4Receivers.PairData.Expand51Part11
public import Erdos361.Certificates.T4Receivers.PairData.Expand51Part12
public import Erdos361.Certificates.T4Receivers.PairData.Expand51Part13
public import Erdos361.Certificates.T4Receivers.PairData.Expand51Part14
public import Erdos361.Certificates.T4Receivers.PairData.Expand51Part15

/-! # Generated receiver pair census -/

@[expose] public section

namespace Erdos361.Certificates.T4Receivers

/-- The exhaustively enumerated mixed-sum supports at order 51. -/
def sumSupports51 : List ℕ :=
    [72654221086885, 72654225281157, 23101023726085, 149826782241329, 300313311480081, 149826786435601, 106670621595745, 321077024803105, 291512871100705, 215650585298465, 72638738301985, 360923593212961, 106670625790017, 1152494887551361, 321077028997377, 2181431202676737]

/-- The split root enumeration returns the certified list at order 51. -/
theorem searchSumSupports51 : searchSumSupports 51 12 1 initial =
    sumSupports51 := by
  change rootSlice 51 11 1 39 = _
  simp only [rootSlice_append 51 11 1 2 37,
    rootSlice_append 51 11 3 2 35,
    rootSlice_append 51 11 5 2 33,
    rootSlice_append 51 11 7 2 31,
    rootSlice_append 51 11 9 2 29,
    rootSlice_append 51 11 11 2 27,
    rootSlice_append 51 11 13 6 21,
    rootSlice_append 51 11 19 6 15,
    rootSlice_append 51 11 25 6 9,
    rootSlice_append 51 11 31 6 3,
    rootSlice51_0, rootSlice51_1, rootSlice51_2, rootSlice51_3, rootSlice51_4, rootSlice51_5, rootSlice51_6, rootSlice51_7, rootSlice51_8, rootSlice51_9, rootSlice51_10, sumSupports51,
    Nat.reduceAdd, List.nil_append, List.cons_append]

/-- Each enumerated sum support passes the pair census at order 51. -/
theorem checkPairs51 : sumSupports51.all (fun c =>
    checkPairs 51 14 13 c rawPairs51) = true := by
  change ([72654221086885] ++
    [72654225281157] ++
    [23101023726085] ++
    [149826782241329] ++
    [300313311480081] ++
    [149826786435601] ++
    [106670621595745] ++
    [321077024803105] ++
    [291512871100705] ++
    [215650585298465] ++
    [72638738301985] ++
    [360923593212961] ++
    [106670625790017] ++
    [1152494887551361] ++
    [321077028997377] ++
    [2181431202676737]).all (fun c =>
    checkPairs 51 14 13 c rawPairs51) = true
  simp only [List.all_append, expandSlice51_0, expandSlice51_1, expandSlice51_2, expandSlice51_3, expandSlice51_4, expandSlice51_5, expandSlice51_6, expandSlice51_7, expandSlice51_8, expandSlice51_9, expandSlice51_10, expandSlice51_11, expandSlice51_12, expandSlice51_13, expandSlice51_14, expandSlice51_15, Bool.true_and]

end Erdos361.Certificates.T4Receivers
