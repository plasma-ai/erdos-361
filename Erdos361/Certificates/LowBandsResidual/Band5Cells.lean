module

public import Erdos361.Certificates.LowBandsResidual.Band5Terminal
public import Erdos361.Certificates.LowBandsResidual.CellSound

/-! # Certificates for the band-five positive scales -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual

open Erdos361.Certificates.BandsScalar
open Erdos361.Certificates.BandsCoupled (Word gq)

/-- The pair checker uses the same top and terminal density bounds as the terminal checker. -/
def band5PairBranch (fixed : Bool) : Branch :=
  ⟨band5TopCap fixed, band5StripCap fixed, NQ.ofFrac 5 42,
    NQ.ofNat 0, NQ.ofNat 0, NQ.ofNat 0, []⟩

/-- The first word in the fixed top intervals requiring disjoint pairs. -/
def band5PairFirst : Word := ⟨2, 3, 4, 3, 318181818182⟩

/-- The second word there uses the two other slots. -/
def band5PairSecond : Word := ⟨1, 4, 4, 3, 315789473685⟩

/-- The pair checker reads the interval geometry independently of the affine closing fields. -/
def Band5TerminalCell.pairGeometry (c : Band5TerminalCell) : Cell :=
  ⟨c.lo, c.hi, c.rows, NQ.ofNat 0, NQ.ofNat 0, NQ.ofNat 0, NQ.ofNat 0, []⟩

/-- The unpaired rows in the two-word comparison. -/
def band5UnpairedSum (c : Band5TerminalCell) (fixed : Bool) : NQ :=
  sumQ ([0, 5, 6, 7, 8].map (band5FrozenRowCap c fixed))

/-- Validate the two disjoint words and their combined bound with the unpaired rows. -/
def band5TwoPairsOK (c : Band5TerminalCell) (fixed : Bool) : Bool :=
  let cap := band5TopCap fixed
  let strip := band5StripCap fixed
  let pairs := (gq band5PairFirst.bound).add (gq band5PairSecond.bound)
  Nat.beq c.rows 9 && wordLE 420 38 profile5 cap strip c.pairGeometry band5PairFirst &&
    wordLE 420 38 profile5 cap strip c.pairGeometry band5PairSecond &&
    ((band5UnpairedSum c fixed).add (c.hi.mul pairs)).le (baseline 5)

/-- The recorded argument for the two masses or for the full row sum in a cell. -/
inductive Band5CellProof where
  /-- The pure bounds already close. -/
  | plain
  /-- One mixed word joins an early row and the terminal row. -/
  | terminal (word : Band5TerminalWord)
  /-- The affine pair bound uses the frozen row coefficient and the three terminal choices. -/
  | pair (coeff small large tail : NQ) (choices : List Selection) (words : List Word)
  /-- Two words use disjoint pairs of nonterminal rows. -/
  | twoPairs
  /-- A separate argument is required for this interval. -/
  | uncovered

/-- One recorded interval for a selected top alternative. -/
structure Band5Cell where
  /-- The interval and its row count. -/
  cell : Band5TerminalCell
  /-- The argument used on this interval. -/
  proof : Band5CellProof

/-- Check the row count and the numerical comparison for the recorded argument. -/
def Band5Cell.check (fixed : Bool) (c : Band5Cell) : Bool :=
  let x := c.cell
  x.check && match c.proof with
  | .plain => (band5FrozenRowSum x fixed).le (baseline 5)
  | .terminal word => word.check x fixed
  | .pair coeff small large tail choices words =>
    wordCellOK 420 38 profile5 (band5PairBranch fixed)
      ⟨⟨x.lo, x.hi, x.rows, coeff, small, large, tail, choices⟩, words⟩
  | .twoPairs => band5TwoPairsOK x fixed
  | .uncovered => true

/-- Check that the intervals meet consecutively and reach the specified endpoint. -/
def band5CellChain (finish : NQ) : NQ → List Band5Cell → Bool
  | left, [] => finish.le left
  | left, c :: cs => left.le c.cell.lo && c.cell.lo.le left && band5CellChain finish c.cell.hi cs

/-- A passing chain covers every scale from its left edge through its right edge. -/
theorem band5CellChain_cover {a : ℝ} {finish : NQ} (ha : a ≤ real finish) :
    ∀ {left : NQ} {cells : List Band5Cell}, real left < a →
      band5CellChain finish left cells = true →
      ∃ c ∈ cells, real c.cell.lo < a ∧ a ≤ real c.cell.hi := by
  intro left cells
  induction cells generalizing left with
  | nil =>
    intro hlo hok
    exact False.elim ((ha.trans (le_real hok)).not_gt hlo)
  | cons c cs ih =>
    intro hlo hok
    simp only [band5CellChain, Bool.and_eq_true] at hok
    have hlo' := (le_real hok.1.2).trans_lt hlo
    rcases le_or_gt a (real c.cell.hi) with ha' | ha'
    · exact ⟨c, List.mem_cons_self, hlo', ha'⟩
    · obtain ⟨e, he, hel, heu⟩ := ih ha' hok.2
      exact ⟨e, List.mem_cons_of_mem _ he, hel, heu⟩

end Erdos361.Certificates.LowBandsResidual
