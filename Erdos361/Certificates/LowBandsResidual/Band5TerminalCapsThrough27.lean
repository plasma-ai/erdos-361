module

public import Erdos361.Certificates.LowBandsResidual.Band5Profile27
public import Erdos361.Certificates.LowBandsResidual.Band5Terminal
public import Erdos361.Certificates.LowBandsResidual.Cells
public import Erdos361.Certificates.LowBandsResidual.TerminalCells
public import Erdos361.Certificates.LowBandsResidual.TerminalCosts
import Erdos361.Certificates.BandsCoupled.CellSound

/-! # Frozen slots for the band-five terminal cells -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual

open Erdos361 (bandJoin scalarArity scalarDensity scalarLast)
open Erdos361.Certificates.BandsScalar
open Erdos361.Certificates.BandsCoupled (real_min real_max real_mul real_divNat real_nsmul real_tsub)

/-- The ordinary cap at the right endpoint, with an extra physical bound on the last slot. -/
def band5FrozenRowCapThrough27 (c : Band5TerminalCell) (fixed : Bool) (i : ℕ) : NQ :=
  let cap := band5TopCap fixed
  let ordinary := c.hi.mul (frozenDensity profile5Through27 cap c.lo i)
  if Nat.beq i (Nat.sub c.rows 1) then
    let h := frozenArity (top 5) c.lo i
    let p := profile5Through27.atArity h
    let w := c.width
    let small := ((c.hi.mul p.1).divNat 2).min (w.mul p.1)
    let large := w.mul p.2
    let tail := c.hi.divNat h
    let terminal := (w.min (small.max (large.max tail))).min
      ((w.mul (band5StripCap fixed)).min (c.hi.mul cap))
    ordinary.min terminal
  else ordinary

/-- The sum of all frozen slot caps. -/
def band5FrozenRowSumThrough27 (c : Band5TerminalCell) (fixed : Bool) : NQ :=
  sumQ ((List.range c.rows).map (band5FrozenRowCapThrough27 c fixed))

/-- The sum of the frozen slot caps outside the two slots of a terminal word. -/
def band5FrozenOtherSumThrough27 (c : Band5TerminalCell) (fixed : Bool) (earlier : ℕ) : NQ :=
  sumQ (((List.range (Nat.sub c.rows 1)).filter fun i => !(Nat.beq i earlier)).map
    (band5FrozenRowCapThrough27 c fixed))

/-- A word respects the strict budget and closes the frozen mass bound at a given last cap. -/
def Band5TerminalWord.checkWithOtherThrough27 (c : Band5TerminalCell) (fixed : Bool)
    (cap otherCap : NQ)
    (w : Band5TerminalWord) : Bool :=
  let earlier := (top 5).tsub (NQ.nsmul w.earlier c.lo)
  let last := (top 5).tsub (NQ.nsmul (Nat.sub c.rows 1) c.lo)
  Nat.blt (Nat.succ w.earlier) c.rows &&
    ((NQ.nsmul w.left earlier).add (NQ.nsmul w.right last)).lt ((NQ.ofNat 1).add c.lo) &&
    Nat.blt 0 w.stop && terminalCostsOK 420 28 w.stop w.left w.right w.large w.small &&
    terminalWordOK (baseline 5) otherCap
      (band5FrozenRowCapThrough27 c fixed w.earlier) cap c.hi c.width w.left w.right w.large w.small

/-- Check a terminal word with the other rows bounded by the frozen sum. -/
def Band5TerminalWord.checkWithLastThrough27 (c : Band5TerminalCell) (fixed : Bool) (cap : NQ)
    (w : Band5TerminalWord) : Bool :=
  w.checkWithOtherThrough27 c fixed cap (band5FrozenOtherSumThrough27 c fixed w.earlier)

/-- Check a terminal word with the last cap computed from the frozen profile. -/
def Band5TerminalWord.checkThrough27 (c : Band5TerminalCell) (fixed : Bool) (w : Band5TerminalWord) : Bool :=
  w.checkWithLastThrough27 c fixed (band5FrozenRowCapThrough27 c fixed (Nat.sub c.rows 1))

/-- The ordinary slot cap uses the scalar density at the frozen arity. -/
theorem real_band5FrozenRowCapThrough27_before {c : Band5TerminalCell} {fixed : Bool} {i : ℕ}
    (hi : i ≠ c.rows - 1) (height : (i : ℝ) * real c.lo ≤ bandJoin 5) :
    real (band5FrozenRowCapThrough27 c fixed i) =
      real c.hi * scalarDensity residualSmall5Through27 residualLarge5Through27 (real (band5TopCap fixed))
        (scalarArity (real c.lo) (bandJoin 5 - i * real c.lo)) := by
  have har := frozenArity_eq (t := top 5) (a := c.lo) (i := i) (by rwa [real_top])
  rw [real_top] at har
  have hindex : profile5Through27.index = 5 := rfl
  simp [band5FrozenRowCapThrough27, Nat.beq_eq, hi, real_mul, frozenDensity, real_clipped, hindex, har,
    scalarDensity, residualSmall5Through27, residualLarge5Through27, profileSmall, profileLarge]

/-- The final slot keeps both the ordinary density cap and the physical strip cap. -/
theorem real_band5FrozenRowCapThrough27_last {c : Band5TerminalCell} {fixed : Bool}
    (height : ((c.rows - 1 : ℕ) : ℝ) * real c.lo ≤ bandJoin 5) :
    let h := scalarArity (real c.lo) (bandJoin 5 - ((c.rows - 1 : ℕ) : ℝ) * real c.lo)
    real (band5FrozenRowCapThrough27 c fixed (c.rows - 1)) =
      min (real c.hi * scalarDensity residualSmall5Through27 residualLarge5Through27 (real (band5TopCap fixed)) h)
        (scalarLast residualSmall5Through27 residualLarge5Through27 (real (band5TopCap fixed))
          (real (band5StripCap fixed)) (real c.hi) (real c.width) h) := by
  have har := frozenArity_eq (t := top 5) (a := c.lo) (i := c.rows - 1) (by rwa [real_top])
  rw [real_top] at har
  have hindex : profile5Through27.index = 5 := rfl
  simp [band5FrozenRowCapThrough27, Nat.sub_eq, real_mul, real_min, real_max, real_divNat, frozenDensity,
    real_clipped, hindex, har, scalarDensity, scalarLast, residualSmall5Through27, residualLarge5Through27,
    profileSmall, profileLarge]

/-- The full mass is bounded by the sum of its frozen slot caps. -/
theorem band5FrozenRowSumThrough27_sound {c : Band5TerminalCell} {fixed : Bool} {mass : ℕ → ℝ}
    (hrow : ∀ i < c.rows, mass i ≤ real (band5FrozenRowCapThrough27 c fixed i)) :
    (∑ i ∈ Finset.range c.rows, mass i) ≤ real (band5FrozenRowSumThrough27 c fixed) := by
  rw [band5FrozenRowSumThrough27, real_sumQ, List.map_map, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  exact Finset.sum_le_sum fun i hi => hrow i (Finset.mem_range.mp hi)

/-- The mass outside the word is bounded by the sum of those frozen slot caps. -/
theorem band5FrozenOtherSumThrough27_sound {c : Band5TerminalCell} {fixed : Bool} {earlier : ℕ} {mass : ℕ → ℝ}
    (hrow : ∀ i < c.rows, mass i ≤ real (band5FrozenRowCapThrough27 c fixed i)) :
    (∑ i ∈ (Finset.range (c.rows - 1)).erase earlier, mass i) ≤
      real (band5FrozenOtherSumThrough27 c fixed earlier) := by
  rw [band5FrozenOtherSumThrough27, real_sumQ, List.map_map,
    ← List.sum_toFinset _ (List.nodup_range.filter _)]
  have hindices :
      ((List.range (Nat.sub c.rows 1)).filter fun i => !(Nat.beq i earlier)).toFinset =
        (Finset.range (c.rows - 1)).erase earlier := by
    ext i
    simp [Nat.sub_eq, ← Bool.not_eq_true, Nat.beq_eq, and_comm]
  rw [hindices]
  refine Finset.sum_le_sum fun i hi => hrow i ?_
  have h := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
  omega

end Erdos361.Certificates.LowBandsResidual
