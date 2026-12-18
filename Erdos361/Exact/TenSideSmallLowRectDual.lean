module

public import Erdos361.Exact.TenSideSmallData
public import Erdos361.Certificates.MovingCells.Sound
import Erdos361.UpperBound.Rows.T5b.Reverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A strict dual comparison on the order-thirteen ramp

Retain the rows and the geometry of the cell. A certificate with
a slightly lower intercept gives strictness throughout the cell.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates Certificates.MovingCells

def tenSideCell (c : Cell) : Cell :=
  { c with
    slope := SQ.ofNQ (NQ.ofFrac 4 13)
    intercept := SQ.negate (SQ.ofNQ (NQ.ofFrac 100000001 2600000000)) }

theorem ten_side_dual {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : TenSideSmallData U S P a s) (ha : 0 < a) {c : Cell}
    (hc : cellOK (tenSideCell c) = true)
    (hsl : (c.s0.val : ℝ) ≤ s) (hsr : s ≤ c.s1.val)
    (hal : (c.a0.val : ℝ) ≤ a) (har : a ≤ c.a1.val)
    (hrows : s ≤ ((c.bins : ℝ) + 1) * a → ∀ r ∈ c.rows,
      ∑ i ∈ Finset.range c.bins, coeff r i * windowMass P a (s - i * a) ≤
        r.cost (position c.s0.val c.s1.val s) (position c.a0.val c.a1.val a)) : False := by
  have hr : s ≤ ((c.bins : ℝ) + 1) * a :=
    hsr.trans ((cellOK_reach hc).trans (mul_le_mul_of_nonneg_left hal (by positivity)))
  have h := T5b.profile_le_of_cell D.hP ha hc hsl hsr hal har (hrows hr)
  norm_num [tenSideCell, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] at h
  linarith only [h, D.hm]

end Erdos361.Reciprocal
