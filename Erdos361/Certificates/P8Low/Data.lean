module

public import Erdos361.Certificates.P8Low.Checker

/-! # Generated order-nine and affine endpoint checks for P8 -/

@[expose] public section

namespace Erdos361.Certificates.P8Low

/-- The eight doubled-omitting supports at target three. -/
def supports : List (List ℕ) := [
  [0, 1, 4, 5],
  [0, 1, 4, 7],
  [0, 1, 5, 8],
  [0, 1, 7, 8],
  [0, 2, 4, 5],
  [0, 2, 4, 7],
  [0, 2, 5, 8],
  [0, 2, 7, 8]]

/-- Every admissible support occurs in the table. -/
theorem supports_complete : supportClosure supports = true := by
  decide +kernel

/-- Each listed support reaches three with any two additional nonzero labels. -/
theorem supports_hit : supportHits supports = true := by
  decide +kernel

/-- The first hitting length of each nonzero residue at target three. -/
def hits : List ℕ := [3, 6, 1, 3, 6, 2, 3, 6]

/-- All eight direct hitting lengths are at most six. -/
theorem hits_ok : directHits hits = true := by
  decide +kernel

/-- Affine gates on the closed smallSample scale cell. -/
def smallSampleData : List RankHigh.Gate := [
  ⟨⟨5, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 6⟩⟩,
  ⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 6⟩⟩,
  ⟨⟨0, 0⟩, ⟨5, 0⟩, ⟨3, 6⟩, ⟨0, 0⟩⟩,
  ⟨⟨116, 142⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨116, 2144⟩⟩]

/-- The smallSample scale gates hold at both endpoints. -/
theorem smallSampleData_ok :
    smallSampleData.all (RankHigh.Gate.check ⟨1, 14⟩ ⟨3, 34⟩) = true := by
  decide +kernel

/-- Affine gates on the closed smallOrders scale cell. -/
def smallOrdersData : List RankHigh.Gate := [
  ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 6⟩, ⟨0, 0⟩⟩,
  ⟨⟨13, 55⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨5, 391⟩⟩,
  ⟨⟨1, 5⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 2519⟩⟩]

/-- The smallOrders scale gates hold at both endpoints. -/
theorem smallOrdersData_ok :
    smallOrdersData.all (RankHigh.Gate.check ⟨1, 14⟩ ⟨3, 27⟩) = true := by
  decide +kernel

/-- Affine gates on the closed threeSeven scale cell. -/
def threeSevenData : List RankHigh.Gate := [
  ⟨⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 6⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨9, 13⟩, ⟨3, 55⟩, ⟨0, 0⟩⟩,
  ⟨⟨1, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1175⟩⟩]

/-- The threeSeven scale gates hold at both endpoints. -/
theorem threeSevenData_ok :
    threeSevenData.all (RankHigh.Gate.check ⟨1, 13⟩ ⟨9, 118⟩) = true := by
  decide +kernel

/-- Affine gates on the closed threeEight scale cell. -/
def threeEightData : List RankHigh.Gate := [
  ⟨⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨9, 6⟩⟩,
  ⟨⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 6⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨5, 7⟩, ⟨3, 55⟩, ⟨0, 0⟩⟩,
  ⟨⟨1, 6⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 391⟩⟩]

/-- The threeEight scale gates hold at both endpoints. -/
theorem threeEightData_ok :
    threeEightData.all (RankHigh.Gate.check ⟨9, 118⟩ ⟨3, 34⟩) = true := by
  decide +kernel

/-- Affine gates on the closed threeNine scale cell. -/
def threeNineData : List RankHigh.Gate := [
  ⟨⟨19, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨11, 6⟩⟩,
  ⟨⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 6⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨11, 17⟩, ⟨3, 55⟩, ⟨0, 0⟩⟩,
  ⟨⟨3, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 1175⟩⟩]

/-- The threeNine scale gates hold at both endpoints. -/
theorem threeNineData_ok :
    threeNineData.all (RankHigh.Gate.check ⟨3, 34⟩ ⟨27, 307⟩) = true := by
  decide +kernel

/-- Affine gates on the closed fourTwelve scale cell. -/
def fourTwelveData : List RankHigh.Gate := [
  ⟨⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩,
  ⟨⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 6⟩⟩,
  ⟨⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 6⟩, ⟨0, 0⟩⟩,
  ⟨⟨5, 41⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨5, 1175⟩⟩,
  ⟨⟨0, 0⟩, ⟨65, 83⟩, ⟨3, 55⟩, ⟨0, 0⟩⟩]

/-- The fourTwelve scale gates hold at both endpoints. -/
theorem fourTwelveData_ok :
    fourTwelveData.all (RankHigh.Gate.check ⟨1, 14⟩ ⟨19, 279⟩) = true := by
  decide +kernel

/-- Affine gates on the closed fourThirteen scale cell. -/
def fourThirteenData : List RankHigh.Gate := [
  ⟨⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩,
  ⟨⟨40, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨19, 6⟩⟩,
  ⟨⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 6⟩, ⟨0, 0⟩⟩,
  ⟨⟨5, 41⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨5, 1175⟩⟩,
  ⟨⟨0, 0⟩, ⟨419, 545⟩, ⟨3, 55⟩, ⟨0, 0⟩⟩]

/-- The fourThirteen scale gates hold at both endpoints. -/
theorem fourThirteenData_ok :
    fourThirteenData.all (RankHigh.Gate.check ⟨19, 279⟩ ⟨3, 42⟩) = true := by
  decide +kernel

/-- Affine gates on the closed fourFourteenEarly scale cell. -/
def fourFourteenEarlyData : List RankHigh.Gate := [
  ⟨⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩,
  ⟨⟨43, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 6⟩, ⟨0, 0⟩⟩,
  ⟨⟨5, 41⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨5, 1175⟩⟩,
  ⟨⟨0, 0⟩, ⟨16, 20⟩, ⟨3, 55⟩, ⟨0, 0⟩⟩]

/-- The fourFourteenEarly scale gates hold at both endpoints. -/
theorem fourFourteenEarlyData_ok :
    fourFourteenEarlyData.all (RankHigh.Gate.check ⟨3, 42⟩ ⟨4, 56⟩) = true := by
  decide +kernel

/-- Affine gates on the closed fourFourteenLate scale cell. -/
def fourFourteenLateData : List RankHigh.Gate := [
  ⟨⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩,
  ⟨⟨43, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 6⟩, ⟨0, 0⟩⟩,
  ⟨⟨5, 41⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨5, 1175⟩⟩,
  ⟨⟨139, 41⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 55⟩⟩]

/-- The fourFourteenLate scale gates hold at both endpoints. -/
theorem fourFourteenLateData_ok :
    fourFourteenLateData.all (RankHigh.Gate.check ⟨4, 56⟩ ⟨1, 13⟩) = true := by
  decide +kernel

end Erdos361.Certificates.P8Low
