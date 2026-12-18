module

public import Erdos361.UpperBound.Outer.LowBands.Band6FixedDonorCover
public import Erdos361.UpperBound.Outer.LowBands.Band6PositiveCover
import Mathlib.Tactic.NormNum

/-! # Strict plain and terminal checks at the sixth join

A cell that misses the strict target is covered by sixteen equal pieces.
Each piece keeps the multiplicities and quotient costs, but uses its own
endpoints for the row caps, the physical width and the word budget.
-/

@[expose] public section

namespace Erdos361.Reciprocal.SixCells

open Certificates Certificates.LowBandsResidual
open Certificates.BandsScalar (real le_real)

def budget : NQ := NQ.ofFrac 124999993 7000000000

theorem real_budget : real budget = 1 / 56 - 1 / 1000000000 := by
  norm_num [real, budget, NQ.val_ofFrac]

def strictCheck (fixed : Bool) (c : Band6TerminalCell) : Band6TerminalBranch → Bool
  | .plain _ => (band6FrozenRowSum c fixed).le budget
  | .word i r h _ _ _ large small =>
    let top := NQ.ofFrac 9 56
    let earlier := top.tsub (NQ.nsmul i c.lo)
    let last := top.tsub (NQ.nsmul (Nat.sub c.rows 1) c.lo)
    Nat.blt (Nat.succ i) c.rows &&
      ((NQ.nsmul r earlier).add (NQ.nsmul h last)).lt ((NQ.ofNat 1).add c.lo) &&
      terminalCostsOK 420 32 48 r h large small &&
      terminalWordOK budget (band6FrozenOtherSum c fixed i) (band6FrozenRowCap c fixed i)
        (band6FrozenRowCap c fixed (Nat.sub c.rows 1)) c.hi c.width r h large small
  | .donor => false

private def pieces (c : Band6TerminalCell) : List Band6TerminalCell :=
  let boundary := fun i => ((NQ.nsmul (16 - i) c.lo).add (NQ.nsmul i c.hi)).divNat 16
  (List.range 16).map fun i => band6PlainCell (boundary i) (boundary (i + 1)) c.rows

private def chain (fixed : Bool) (b : Band6TerminalBranch) (finish : NQ) :
    NQ → List Band6TerminalCell → Bool
  | left, [] => finish.le left
  | left, c :: cs =>
    c.lo.le left && c.check && strictCheck fixed c b && chain fixed b finish c.hi cs

private def covered (fixed : Bool) (c : Band6TerminalCell) : Bool :=
  let b := cond fixed c.fixed c.diverging
  strictCheck fixed c b || chain fixed b c.hi c.lo (pieces c)

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem terminal_ok (fixed : Bool) : band6TerminalCells.all (covered fixed) = true := by
  cases fixed <;> decide +kernel

private theorem chain_cover {fixed : Bool} {a : ℝ} {b : Band6TerminalBranch}
    {finish : NQ} (hu : a ≤ real finish) :
    ∀ {left : NQ} {cs : List Band6TerminalCell}, real left < a →
      chain fixed b finish left cs = true →
      ∃ c : Band6TerminalCell, c.check = true ∧ real c.lo < a ∧ a ≤ real c.hi ∧
        strictCheck fixed c b = true := by
  intro left cs
  induction cs generalizing left with
  | nil =>
    intro hlo hok
    exact ((hu.trans (le_real hok)).not_gt hlo).elim
  | cons c cs ih =>
    intro hlo hok
    simp only [chain, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨hl, hc⟩, hstrict⟩, hnext⟩ := hok
    rcases le_or_gt a (real c.hi) with hhi | hhi
    · exact ⟨c, hc, (le_real hl).trans_lt hlo, hhi, hstrict⟩
    exact ih hhi hnext

theorem terminal_cover {c : Band6TerminalCell} (hc : c ∈ band6TerminalCells)
    (fixed : Bool) {a : ℝ} (hlo : real c.lo < a) (hhi : a ≤ real c.hi) :
    ∃ d : Band6TerminalCell, d.check = true ∧ real d.lo < a ∧ a ≤ real d.hi ∧
      strictCheck fixed d (cond fixed c.fixed c.diverging) = true := by
  have h := List.all_eq_true.mp (terminal_ok fixed) c hc
  simp only [covered, Bool.or_eq_true] at h
  rcases h with h | h
  · exact ⟨c, List.all_eq_true.mp band6TerminalCells_checked.2 c hc, hlo, hhi, h⟩
  exact chain_cover hhi hlo h

private def plainCheck (c : Band6TerminalCell) : Bool :=
  (band6FrozenRowSum c false).le budget && (band6FrozenRowSum c true).le budget

private theorem plain_ok : band6PlainCells.all plainCheck = true := by
  simp only [band6PlainCells, List.all_append, Bool.and_eq_true]
  repeat' first | apply And.intro | decide +kernel

theorem plain_check {c : Band6TerminalCell} (hc : c ∈ band6PlainCells) (fixed : Bool) :
    (band6FrozenRowSum c fixed).le budget = true := by
  have h := List.all_eq_true.mp plain_ok c hc
  simp only [plainCheck, Bool.and_eq_true] at h
  cases fixed
  · exact h.1
  · exact h.2

theorem donor_ok : band6DonorCells.all (fun c =>
    c.check && (band6FrozenRowSum c true).le budget) = true := by decide +kernel

end Erdos361.Reciprocal.SixCells
