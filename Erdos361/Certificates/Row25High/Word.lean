module

public import Erdos361.Certificates.Row25High.Donor

/-! # Checked budgets for the donor words in High -/

@[expose] public section

namespace Erdos361.Certificates.Row25High

/-- The occupied positions and their counts, in decreasing cutoff order. -/
def occupied (word : List ℕ) : List (ℕ × ℕ) :=
  (List.range word.length).filterMap fun i =>
    let h := word.getD i 0
    if h = 0 then none else some (i, h)

/-- The coefficient list of a word with two occupied positions. -/
def pairCoeff (i j h k n : ℕ) : ℤ :=
  (if n = i then (h : ℤ) else 0) + if n = j then (k : ℤ) else 0

/-- A word coefficient is zero beyond its last stored window. -/
def countAt (word : List ℕ) (i : ℕ) : ℕ := word.getD i 0

/-- The total length of the word. -/
def wordLength (word : List ℕ) : ℕ :=
  countAt word 0 + countAt word 1 + countAt word 2 + countAt word 3

/-- The weighted index of the word, used in its total cutoff. -/
def wordIndex (word : List ℕ) : ℕ :=
  countAt word 1 + 2 * countAt word 2 + 3 * countAt word 3

/-- The total number of donor copies assigned to the word. -/
def donorCopies (word alloc : List ℕ) : ℕ :=
  countAt word 0 * countAt alloc 0 + countAt word 1 * countAt alloc 1 +
    countAt word 2 * countAt alloc 2 + countAt word 3 * countAt alloc 3

/-- The assigned donor copies fit one slot at the given index. -/
def allocationOK (c : Cell) (donor slot copies : ℕ) : Bool :=
  c.affineOK ⟨(copies : ℚ) - 1, (slot : ℚ) - copies * donor, 0⟩

/-- The coefficient of a full word or of its componentwise halved word. -/
def wordCoefficient (half : Bool) (word : List ℕ) (i : ℕ) : ℕ :=
  if half then countAt word i / 2 else countAt word i

/-- The word holds enough donor copies to exclude its fixed quotient. -/
def donorWordOK (c : Cell) (i d k : ℕ) (word alloc : List ℕ) (half : Bool) (cap : ℚ) : Bool :=
  decide (i < c.size ∧ d ∣ 4620 ∧ word.length = c.size ∧ alloc.length = c.size ∧
    2 ≤ wordLength word ∧ 2 * k + 1 ≤ donorCopies word alloc ∧
    (if half then c.scaleHi / 2 else c.scaleHi) ≤ cap) &&
  c.strictAffineOK ⟨wordLength word, -((wordIndex word : ℚ) + 1), -1⟩ &&
  allocationOK c i 0 (countAt alloc 0) && allocationOK c i 1 (countAt alloc 1) &&
  allocationOK c i 2 (countAt alloc 2) &&
  (decide (c.size ≤ 3) || allocationOK c i 3 (countAt alloc 3))

end Erdos361.Certificates.Row25High
