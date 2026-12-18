module

public import Erdos361.Certificates.A10.P8High.Checker

/-! # Generated rank and affine comparisons for the high P8 branch -/

@[expose] public section

namespace Erdos361.Certificates.A10.P8High

/-- The 39 bounded mixed-index rank cases. -/
def rankData : List Rank := [
  (7, 1, 1),
  (7, 2, 1),
  (7, 2, 2),
  (8, 1, 1),
  (8, 2, 1),
  (8, 2, 2),
  (8, 3, 1),
  (9, 1, 1),
  (9, 2, 1),
  (9, 2, 2),
  (9, 3, 1),
  (9, 3, 2),
  (11, 1, 1),
  (11, 2, 1),
  (11, 2, 2),
  (11, 3, 1),
  (11, 3, 2),
  (11, 3, 3),
  (11, 4, 1),
  (13, 1, 1),
  (13, 2, 1),
  (13, 2, 2),
  (13, 3, 1),
  (13, 3, 2),
  (13, 3, 3),
  (13, 4, 1),
  (13, 4, 2),
  (13, 4, 3),
  (14, 1, 1),
  (14, 2, 1),
  (14, 2, 2),
  (14, 3, 1),
  (14, 3, 2),
  (14, 3, 3),
  (14, 4, 1),
  (14, 4, 2),
  (14, 4, 3),
  (14, 4, 4),
  (14, 5, 1)]

/-- The rank cases are complete and satisfy both endpoint bounds. -/
theorem rankData_ok : ranksOK rankData = true := by decide +kernel

/-- The affine inequalities for the high P8 minimum interval. -/
def gateData : List RankHigh.Gate := [
  ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 6⟩, ⟨0, 0⟩⟩,
  ⟨⟨7, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 20⟩⟩,
  ⟨⟨0, 0⟩, ⟨17, 59⟩, ⟨1, 27⟩, ⟨0, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 13⟩⟩,
  ⟨⟨0, 0⟩, ⟨3, 0⟩, ⟨13, 27⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 7⟩, ⟨0, 0⟩⟩,
  ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 27⟩⟩,
  ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 13⟩⟩,
  ⟨⟨5, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩⟩,
  ⟨⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨41, 55⟩⟩,
  ⟨⟨0, 0⟩, ⟨4, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 6⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 27⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨9, 27⟩, ⟨0, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 6⟩⟩,
  ⟨⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 6⟩⟩,
  ⟨⟨1, 8⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨5, 503⟩⟩,
  ⟨⟨0, 0⟩, ⟨3, 6⟩, ⟨3, 55⟩, ⟨0, 0⟩⟩]

/-- Each high P8 inequality passes at both endpoints. -/
theorem gateData_ok : gateData.all (RankHigh.Gate.check lower upper) = true := by decide +kernel

end Erdos361.Certificates.A10.P8High
