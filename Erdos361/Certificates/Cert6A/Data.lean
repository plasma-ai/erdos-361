module

public import Erdos361.Certificates.Cert6A.Checker

/-! # Prime-rank LP duals (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Cert6A

/-- Sparse weighted rank rows for prime 11, in prefix-rank order. -/
def rows11 : List (List WeightedRow) := [
  [],
  [(.word [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ⟨1, 9⟩)],
  [(.word [1, 1, 1, 1, 0, 0], ⟨1, 9⟩),
    (.word [1, 1, 1, 0, 0, 0, 0], ⟨1, 4⟩)],
  [(.word [2, 2, 1, 0, 0], ⟨2, 4⟩),
    (.word [2, 1, 1, 1, 0], ⟨1, 4⟩)],
  [(.word [3, 2, 1, 0], ⟨1, 0⟩)],
  [(.word [4, 2, 1], ⟨1, 1⟩),
    (.word [4, 2, 0, 0], ⟨1, 1⟩),
    (.word [3, 3, 1], ⟨1, 1⟩)],
  [(.word [5, 3], ⟨3, 9⟩),
    (.word [5, 2, 0], ⟨1, 1⟩),
    (.word [5, 1, 1], ⟨1, 4⟩),
    (.word [4, 3, 0], ⟨1, 1⟩),
    (.word [4, 2, 1], ⟨1, 1⟩),
    (.word [3, 3, 1], ⟨1, 9⟩)],
  [(.word [6, 2], ⟨4, 4⟩),
    (.word [6, 1, 0], ⟨1, 4⟩),
    (.word [5, 3], ⟨2, 4⟩),
    (.word [5, 2, 0], ⟨1, 4⟩),
    (.word [5, 1, 1], ⟨2, 4⟩),
    (.word [4, 4], ⟨1, 4⟩),
    (.word [4, 3, 0], ⟨3, 4⟩)],
  [(.word [7, 1], ⟨4, 4⟩),
    (.word [7, 0, 0], ⟨1, 4⟩),
    (.word [6, 2], ⟨4, 4⟩),
    (.word [6, 1, 0], ⟨1, 4⟩),
    (.word [5, 3], ⟨4, 4⟩),
    (.word [5, 2, 0], ⟨1, 4⟩),
    (.word [4, 4], ⟨2, 4⟩),
    (.word [4, 3, 0], ⟨1, 4⟩)],
  [(.word [8, 0], ⟨1, 0⟩),
    (.word [7, 1], ⟨1, 0⟩),
    (.word [6, 2], ⟨1, 0⟩),
    (.word [5, 3], ⟨1, 0⟩),
    (.word [4, 4], ⟨1, 1⟩)],
  [(.word [9], ⟨1, 0⟩),
    (.word [8, 0], ⟨1, 0⟩),
    (.word [7, 1], ⟨1, 0⟩),
    (.word [6, 2], ⟨1, 0⟩),
    (.word [5, 3], ⟨1, 0⟩),
    (.word [4, 4], ⟨1, 1⟩)]]

/-- All 11 rank lower bounds pass the dual checker. -/
theorem rows11_ok : ((List.range 11).zip rows11).all
    (fun (J, rs) => dualOK 11 J rs) = true := by
  decide +kernel

/-- Both vacancy endpoints pass the conductor ceiling for prime 11. -/
theorem endpoints11_ok : (List.range 11).all (fun J =>
    endpointOK 11 J ⟨11, 25⟩ ⟨0, 0⟩ ⟨29, 285⟩ &&
    endpointOK 11 J ⟨11, 25⟩ ⟨2, 12⟩ ⟨29, 285⟩) = true := by
  decide +kernel

/-- Sparse weighted rank rows for prime 13, in prefix-rank order. -/
def rows13 : List (List WeightedRow) := [
  [],
  [(.word [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ⟨1, 11⟩)],
  [(.word [1, 1, 1, 1, 0, 0, 0, 0], ⟨1, 3⟩)],
  [(.word [2, 2, 1, 1, 0, 0], ⟨1, 1⟩)],
  [(.word [3, 3, 0, 0, 0, 0], ⟨1, 5⟩),
    (.word [3, 2, 2, 1], ⟨1, 2⟩),
    (.word [3, 2, 1, 1, 0], ⟨1, 2⟩)],
  [(.word [4, 3, 0, 0, 0], ⟨1, 3⟩),
    (.word [4, 2, 2, 0], ⟨1, 3⟩),
    (.word [4, 2, 1, 1], ⟨1, 1⟩),
    (.word [3, 3, 3], ⟨1, 3⟩)],
  [(.word [5, 3, 1], ⟨1, 3⟩),
    (.word [5, 3, 0, 0], ⟨1, 3⟩),
    (.word [5, 2, 1, 0], ⟨1, 1⟩),
    (.word [4, 4, 1], ⟨1, 3⟩),
    (.word [4, 3, 2], ⟨1, 1⟩)],
  [(.word [6, 3, 0], ⟨2, 2⟩),
    (.word [6, 2, 1], ⟨1, 2⟩),
    (.word [5, 4, 0], ⟨1, 2⟩),
    (.word [5, 3, 1], ⟨1, 2⟩),
    (.word [5, 2, 2], ⟨1, 2⟩),
    (.word [4, 4, 1], ⟨1, 2⟩)],
  [(.word [7, 3], ⟨1, 0⟩),
    (.word [6, 2, 1], ⟨1, 0⟩),
    (.word [5, 4, 0], ⟨1, 0⟩)],
  [(.word [8, 2], ⟨1, 0⟩),
    (.word [7, 3], ⟨1, 1⟩),
    (.word [7, 1, 1], ⟨1, 1⟩),
    (.word [6, 4], ⟨1, 1⟩),
    (.word [6, 3, 0], ⟨1, 1⟩),
    (.word [5, 5], ⟨1, 3⟩),
    (.word [5, 4, 0], ⟨1, 1⟩)],
  [(.word [9, 1], ⟨5, 5⟩),
    (.word [9, 0, 0], ⟨1, 5⟩),
    (.word [8, 2], ⟨5, 5⟩),
    (.word [8, 1, 0], ⟨1, 5⟩),
    (.word [7, 3], ⟨5, 5⟩),
    (.word [7, 2, 0], ⟨1, 5⟩),
    (.word [6, 4], ⟨5, 5⟩),
    (.word [6, 3, 0], ⟨1, 5⟩),
    (.word [5, 5], ⟨5, 11⟩),
    (.word [5, 4, 0], ⟨1, 5⟩)],
  [(.word [10, 0], ⟨1, 0⟩),
    (.word [9, 1], ⟨1, 0⟩),
    (.word [8, 2], ⟨1, 0⟩),
    (.word [7, 3], ⟨1, 0⟩),
    (.word [6, 4], ⟨1, 0⟩),
    (.word [5, 5], ⟨1, 1⟩)],
  [(.word [11], ⟨1, 0⟩),
    (.word [10, 0], ⟨1, 0⟩),
    (.word [9, 1], ⟨1, 0⟩),
    (.word [8, 2], ⟨1, 0⟩),
    (.word [7, 3], ⟨1, 0⟩),
    (.word [6, 4], ⟨1, 0⟩),
    (.word [5, 5], ⟨1, 1⟩)]]

/-- All 13 rank lower bounds pass the dual checker. -/
theorem rows13_ok : ((List.range 13).zip rows13).all
    (fun (J, rs) => dualOK 13 J rs) = true := by
  decide +kernel

/-- Both vacancy endpoints pass the conductor ceiling for prime 13. -/
theorem endpoints13_ok : (List.range 13).all (fun J =>
    endpointOK 13 J ⟨11, 25⟩ ⟨0, 0⟩ ⟨37, 363⟩ &&
    endpointOK 13 J ⟨11, 25⟩ ⟨12, 90⟩ ⟨37, 363⟩) = true := by
  decide +kernel

end Erdos361.Certificates.Cert6A
