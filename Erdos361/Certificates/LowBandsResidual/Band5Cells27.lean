module

public import Erdos361.Certificates.LowBandsResidual.Band5TerminalCapsThrough27
public import Erdos361.Certificates.LowBandsResidual.Band5Cells
public import Erdos361.UpperBound.Outer.LowBands.Band5DonorFloors
import Mathlib.Data.List.Permutation

/-! # Certificate forms for the band-five cover through order 27 -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual

open BandsScalar (Selection baseline le_real real sumQ)
open BandsCoupled (Word gq)

inductive Band5CellProof27 where
  | plain
  | terminal (w : Band5TerminalWord)
  | pair (coeff small large tail : NQ) (choices : List Selection) (words : List Word)
  | pairs (words : List Word)
  | mixedTerminal (w : Band5TerminalWord) (words : List Word)
  | donor (donorIndex : ℕ) (w : Band5TerminalWord)

structure Band5Cell27 where
  cell : Band5TerminalCell
  proof : Band5CellProof27

/-- The two row indices of each selected nonterminal word. -/
def band5PairSlots27 (words : List Word) : List ℕ :=
  words.flatMap fun w => [w.first, w.second]

/-- Rows outside the words retain their individual bounds. -/
def band5UnpairedSlots27 (slots : List ℕ) (words : List Word) : List ℕ :=
  slots.filter fun i => !(band5PairSlots27 words).contains i

/-- The ordinary words and the unpaired rows partition the selected row indices. -/
def band5WordCoverOK27 (c : Band5TerminalCell) (fixed : Bool) (slots : List ℕ)
    (words : List Word) : Bool :=
  let cap := band5TopCap fixed
  let strip := band5StripCap fixed
  let paired := band5PairSlots27 words
  let unpaired := band5UnpairedSlots27 slots words
  decide ((paired ++ unpaired).Perm slots) &&
    words.all (wordLE 420 28 profile5Through27 cap strip c.pairGeometry)

/-- The two kinds of frozen upper bounds for the selected rows. -/
def band5WordCoverCap27 (c : Band5TerminalCell) (fixed : Bool) (slots : List ℕ)
    (words : List Word) : NQ :=
  let unpaired := band5UnpairedSlots27 slots words
  let rowCap := band5FrozenRowCapThrough27 c fixed
  (sumQ (unpaired.map rowCap)).add (c.hi.mul (sumQ (words.map fun w => gq w.bound)))

/-- The terminal word has its own bound on the earlier slot and the last slot. -/
def band5TerminalSlots27 (c : Band5TerminalCell) (w : Band5TerminalWord) : List ℕ :=
  (List.range (c.rows - 1)).filter fun i => !(Nat.beq i w.earlier)

def Band5Cell27.check (fixed : Bool) (c : Band5Cell27) : Bool :=
  let x := c.cell
  x.check && match c.proof with
  | .plain => (band5FrozenRowSumThrough27 x fixed).le (baseline 5)
  | .terminal w => w.checkThrough27 x fixed
  | .pair coeff small large tail choices words =>
    wordCellOK 420 28 profile5Through27 (band5PairBranch fixed)
      ⟨⟨x.lo, x.hi, x.rows, coeff, small, large, tail, choices⟩, words⟩
  | .pairs words =>
    band5WordCoverOK27 x fixed (List.range x.rows) words &&
      (band5WordCoverCap27 x fixed (List.range x.rows) words).le (baseline 5)
  | .mixedTerminal w words =>
    let slots := band5TerminalSlots27 x w
    band5WordCoverOK27 x fixed slots words &&
      w.checkWithOtherThrough27 x fixed (band5FrozenRowCapThrough27 x fixed (x.rows - 1))
        (band5WordCoverCap27 x fixed slots words)
  | .donor index w =>
    match Erdos361.band5DonorFloors[index]? with
    | none => false
    | some donor =>
      Nat.beq x.rows donor.cell.rows && donor.cell.lo.le x.lo && x.hi.le donor.cell.hi &&
        w.checkWithLastThrough27 x fixed donor.floor

/-- The two positive chains meet their own staircase endpoint and the common upper endpoint. -/
def band5CellChain27 (finish : NQ) : NQ → List Band5Cell27 → Bool
  | left, [] => finish.le left
  | left, c :: cs =>
    left.le c.cell.lo && c.cell.lo.le left && band5CellChain27 finish c.cell.hi cs

theorem band5CellChain27_cover {a : ℝ} {finish : NQ} (ha : a ≤ real finish) :
    ∀ {left : NQ} {cells : List Band5Cell27}, real left < a →
      band5CellChain27 finish left cells = true →
      ∃ c ∈ cells, real c.cell.lo < a ∧ a ≤ real c.cell.hi := by
  intro left cells
  induction cells generalizing left with
  | nil =>
    intro hlo hok
    exact False.elim ((ha.trans (le_real hok)).not_gt hlo)
  | cons c cs ih =>
    intro hlo hok
    simp only [band5CellChain27, Bool.and_eq_true] at hok
    have hlo' := (le_real hok.1.2).trans_lt hlo
    rcases le_or_gt a (real c.cell.hi) with hhi | hhi
    · exact ⟨c, List.mem_cons_self, hlo', hhi⟩
    · obtain ⟨e, he, hel, heu⟩ := ih hhi hok.2
      exact ⟨e, List.mem_cons_of_mem _ he, hel, heu⟩

end Erdos361.Certificates.LowBandsResidual
