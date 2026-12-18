module

public import Erdos361.Certificates.Row1Middle.Types

/-! # Row 1 middle cells -/

@[expose] public section

namespace Erdos361.Certificates.Row1Middle

def cells11 : List ScaleCell := [
  ⟨(NQ.ofFrac 22012988049 413185360000), (NQ.ofFrac 8811393 165274144), 5, [
    selectedRow (.saturatedFourth 1 1 ⟨(NQ.ofFrac 504794103179 4131853600000), (NQ.ofFrac 504794103179 4131853600000), (NQ.ofFrac 504814762447 2065926800000), (NQ.ofFrac 504814762447 2065926800000)⟩) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 8811393 661096576),
    selectedRow (.saturatedDouble 1 0 2 ⟨(NQ.ofFrac 504794103179 4131853600000), (NQ.ofFrac 504794103179 4131853600000), (NQ.ofFrac 504814762447 2065926800000), (NQ.ofFrac 504814762447 2065926800000)⟩) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 8811393 330548288),
    selectedRow (.physicalPure 8) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 26434179 3636031168),
    selectedRow (.prefix 4) [4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 16598107853 6197780400000)]⟩,
  ⟨(NQ.ofFrac 8811393 165274144), (NQ.ofFrac 894009071 16527414400), 5, [
    selectedRow (.movingHalf 1 0 1) [0, 1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2682027213 90900779200),
    selectedRow (.highPower6 1 2) [2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 894009071 90900779200),
    selectedRow (.quarter 1 3 3) [3, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 894009071 57845950400),
    selectedRow (.prefix 4) [4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 33103249 12395560800)]⟩,
  ⟨(NQ.ofFrac 894009071 16527414400), (NQ.ofFrac 1800887913 33054828800), 5, [
    selectedRow (.movingHalf 1 0 1) [0, 1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 491151249 16527414400),
    selectedRow (.highPower6 1 2) [2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 163717083 16527414400),
    selectedRow (.quarter 1 3 3) [3, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 1800887913 115691900800),
    selectedRow (.prefix 4) [4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 38609313 16527414400)]⟩,
  ⟨(NQ.ofFrac 1800887913 33054828800), (NQ.ofFrac 453439421 8263707200), 5, [
    selectedRow (.movingHalf 1 0 1) [0, 1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1360318263 45450389600),
    selectedRow (.highPower6 1 2) [2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 453439421 45450389600),
    selectedRow (.quarter 1 3 3) [3, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 453439421 28922975200),
    selectedRow (.prefix 4) [4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 265038887 132219315200)]⟩,
  ⟨(NQ.ofFrac 453439421 8263707200), (NQ.ofFrac 365325491 6610965760), 5, [
    selectedRow (.movingHalf 1 0 1) [0, 1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1095976473 36360311680),
    selectedRow (.highPower6 1 2) [2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 365325491 36360311680),
    selectedRow (.prefix 3) [3, 4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 847756291 86768925600)]⟩,
  ⟨(NQ.ofFrac 365325491 6610965760), (NQ.ofFrac 131392659 2361059200), 5, [
    selectedRow (.movingHalf 1 0 1) [0, 1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 394177977 12985825600),
    selectedRow (.highPower6 1 2) [2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 131392659 12985825600),
    selectedRow (.prefix 3) [3, 4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 131007889 13883028096)]⟩,
  ⟨(NQ.ofFrac 131392659 2361059200), (NQ.ofFrac 1852366997 33054828800), 5, [
    selectedRow (.movingHalf 1 0 1) [0, 1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5557100991 181801558400),
    selectedRow (.highPower6 1 2) [2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1852366997 181801558400),
    selectedRow (.prefix 3) [3, 4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1579684643 173537851200)]⟩,
  ⟨(NQ.ofFrac 1852366997 33054828800), (NQ.ofFrac 79 1400), 5, [
    selectedRow (.movingHalf 1 0 1) [0, 1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 237 7700),
    selectedRow (.highPower6 1 2) [2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 79 7700),
    selectedRow (.prefix 3) [3, 4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 434791621 49582243200)]⟩,
  ⟨(NQ.ofFrac 79 1400), (NQ.ofFrac 799 14000), 4, [
    selectedRow (.movingHalf 1 0 1) [0, 1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2397 77000),
    selectedRow (.highPower6 1 2) [2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 799 77000),
    selectedRow (.quarter 1 3 3) [3, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 799 49000)]⟩,
  ⟨(NQ.ofFrac 799 14000), (NQ.ofFrac 101 1750), 4, [
    selectedRow (.movingHalf 1 0 1) [0, 1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 303 9625),
    selectedRow (.highPower6 1 2) [2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 101 9625),
    selectedRow (.prefix 3) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1159 147000)]⟩,
  ⟨(NQ.ofFrac 101 1750), (NQ.ofFrac 817 14000), 4, [
    selectedRow (.highPower6 1 2) [2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 817 77000),
    selectedRow (.movingHalf 1 0 1) [0, 1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2451 77000),
    selectedRow (.prefix 3) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 11 1500)]⟩,
  ⟨(NQ.ofFrac 817 14000), (NQ.ofFrac 1643 28000), 4, [
    selectedRow (.highPower6 1 2) [2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1643 154000),
    selectedRow (.movingHalf 1 0 1) [0, 1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 4929 154000),
    selectedRow (.prefix 3) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1049 147000)]⟩,
  ⟨(NQ.ofFrac 1643 28000), (NQ.ofFrac 59 1000), 4, [
    selectedRow (.highPower6 1 2) [2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 59 5500),
    selectedRow (.movingHalf 1 0 1) [0, 1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 177 5500),
    selectedRow (.prefix 3) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2071 294000)]⟩
]

end Erdos361.Certificates.Row1Middle
