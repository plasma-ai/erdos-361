module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.Sublists

/-! # Pruned enumeration of the mixed receiver sum supports -/

@[expose] public section

namespace Erdos361.Certificates.T4Receivers

/-- The label of the reflection in the target `3`. -/
def mirror (e r : ℕ) : ℕ := Nat.mod (Nat.sub (Nat.add e 3) (Nat.mod r e)) e

/-- Cyclic addition of `r` to the labels of a binary mask. -/
def rotate (e r bits : ℕ) : ℕ :=
  let full := Nat.pow 2 e
  Nat.lor (Nat.mod (Nat.shiftLeft bits r) full)
    (Nat.shiftRight (Nat.mod bits full) (Nat.sub e r))

/-- The support, its double, and their reflections in `3`. -/
structure SumState where
  /-- The support. -/
  support : ℕ
  /-- Reflection of the support. -/
  reflected : ℕ
  /-- The double sumset. -/
  doubled : ℕ
  /-- Reflection of the double sumset. -/
  reflectedDouble : ℕ

/-- The four masks for the support consisting of zero. -/
def initial : SumState := ⟨1, 8, 1, 8⟩

/-- Insert one label and add its pairs to the double sumset. -/
def addLabel (e r : ℕ) (state : SumState) : SumState :=
  let rr := Nat.mul 2 r
  ⟨Nat.lor state.support (Nat.pow 2 r),
    Nat.lor state.reflected (Nat.pow 2 (mirror e r)),
    Nat.lor (Nat.lor state.doubled (rotate e r state.support)) (Nat.pow 2 (Nat.mod rr e)),
    Nat.lor (Nat.lor state.reflectedDouble (rotate e (Nat.sub e r) state.reflected))
      (Nat.pow 2 (mirror e rr))⟩

/-- The double sum omits a match with its reflection. -/
def keep (e : ℕ) (state : SumState) : Bool :=
  Nat.beq (Nat.mod (Nat.land state.doubled state.reflectedDouble) (Nat.pow 2 e)) 0

/-- Search all increasing extensions to the prescribed support size. -/
def searchSumSupports (e : ℕ) : ℕ → ℕ → SumState → List ℕ
  | 0, _, state => [state.support]
  | left + 1, next, state =>
    (List.range' next (Nat.sub (Nat.add e 1) (Nat.add next (left + 1)))).flatMap fun r =>
      let updated := addLabel e r state
      if keep e updated then searchSumSupports e left (r + 1) updated else []

/-- Enumerate the root branches in one consecutive range of first positive labels. -/
def rootSlice (e left first len : ℕ) : List ℕ :=
  (List.range' first len).flatMap fun r =>
    let updated := addLabel e r initial
    if keep e updated then searchSumSupports e left (r + 1) updated else []

/-- Adjacent slices reproduce the root computation on their union. -/
theorem rootSlice_append (e left first m n : ℕ) :
    rootSlice e left first (m + n) =
      rootSlice e left first m ++ rootSlice e left (first + m) n := by
  unfold rootSlice
  rw [← List.flatMap_append, List.range'_append_1]

/-- The ascending list of set bits below `e`. -/
def maskLabels (e bits : ℕ) : List ℕ :=
  (List.range e).filter bits.testBit

/-- Encode a list of cyclic labels as a mask. -/
def listMask : List ℕ → ℕ
  | [] => 0
  | r :: rs => Nat.lor (Nat.pow 2 r) (listMask rs)

/-- The cyclic sumset of two masks. -/
def sumMask (e a b : ℕ) : ℕ :=
  (maskLabels e a).foldr (fun r bits => Nat.lor (rotate e r b) bits) 0

/-- Compare only the cyclic labels in two masks. -/
def sameLabels (e a b : ℕ) : Bool :=
  let full := Nat.pow 2 e
  Nat.beq (Nat.mod a full) (Nat.mod b full)

/-- A label eligible for the long support outside the short support. -/
def available (e c : ℕ) (b : List ℕ) (r : ℕ) : Bool :=
  !(b.contains r) && b.all (fun q => c.testBit ((r + q) % e))

/-- Enumerate the candidate support pairs over one fixed sum support. -/
def expandPairs (e rank longRank c : ℕ) : List (ℕ × ℕ) :=
  let labels := maskLabels e c
  labels.sublists.flatMap fun b =>
    if b.contains 0 && Nat.ble (2 * b.length) rank && Nat.ble (rank - b.length) longRank then
      ((labels.filter (available e c b)).sublistsLen (rank - 2 * b.length)).map fun extra =>
        (listMask (extra ++ b), listMask b)
    else []

/-- Every pair with this exact sum support is listed. -/
def checkPairs (e rank longRank c : ℕ) (pairs : List (ℕ × ℕ)) : Bool :=
  (expandPairs e rank longRank c).all fun (a, b) =>
    !(sameLabels e (sumMask e a b) c) || pairs.contains (a, b)

end Erdos361.Certificates.T4Receivers
