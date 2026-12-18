module

public import Erdos361.Certificates.LowBandsResidual.Band6Profile
public import Erdos361.Certificates.LowBandsResidual.Band6TerminalData
public import Erdos361.Certificates.LowBandsResidual.Cells
import Erdos361.Certificates.BandsCoupled.CellSound

/-! # Frozen slot caps for the band-six terminal cells

The nonterminal cap uses the right endpoint for the width and the left endpoint
for the arity. The terminal cap also freezes the physical width at the left
endpoint. The slot check connects the resulting sums to the recorded box caps
before the mixed budget is applied.
-/

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual

open Erdos361 (bandJoin scalarArity scalarDensity scalarLast)
open Erdos361.Certificates.BandsScalar
open Erdos361.Certificates.BandsCoupled (real_min real_max real_mul real_divNat real_nsmul real_tsub)

/-- The density cap supplied by the top alternative. -/
def band6TopCap (fixed : Bool) : NQ :=
  cond fixed (NQ.ofFrac 8 45) (NQ.ofFrac 1 6)

/-- The strip factor supplied by the top alternative. -/
def band6StripCap (fixed : Bool) : NQ :=
  cond fixed (NQ.ofFrac 8 45) (NQ.ofNat 1)

/-- The ordinary cap at the right endpoint, with an extra physical bound on the last slot. -/
def band6FrozenRowCap (c : Band6TerminalCell) (fixed : Bool) (i : ℕ) : NQ :=
  let cap := band6TopCap fixed
  let ordinary := c.hi.mul (frozenDensity profile6 cap c.lo i)
  if Nat.beq i (Nat.sub c.rows 1) then
    let h := frozenArity (top 6) c.lo i
    let p := profile6.atArity h
    let w := c.width
    let small := ((c.hi.mul p.1).divNat 2).min (w.mul p.1)
    let large := w.mul p.2
    let tail := c.hi.divNat h
    let terminal := (w.min (small.max (large.max tail))).min
      ((w.mul (band6StripCap fixed)).min (c.hi.mul cap))
    ordinary.min terminal
  else ordinary

/-- The sum of all frozen slot caps. -/
def band6FrozenRowSum (c : Band6TerminalCell) (fixed : Bool) : NQ :=
  sumQ ((List.range c.rows).map (band6FrozenRowCap c fixed))

/-- The sum of the frozen slot caps outside the two slots of a terminal word. -/
def band6FrozenOtherSum (c : Band6TerminalCell) (fixed : Bool) (earlier : ℕ) : NQ :=
  sumQ (((List.range (Nat.sub c.rows 1)).filter fun i => !(Nat.beq i earlier)).map
    (band6FrozenRowCap c fixed))

/-- Check that the computed slot caps fit the recorded box for a branch. -/
def Band6TerminalBranch.slotsOK (c : Band6TerminalCell) (fixed : Bool) :
    Band6TerminalBranch → Bool
  | .plain cap => (band6FrozenRowSum c fixed).le cap
  | .word earlier _ _ rest L R _ _ =>
    (band6FrozenRowCap c fixed earlier).le L &&
      (band6FrozenRowCap c fixed (Nat.sub c.rows 1)).le R &&
      (band6FrozenOtherSum c fixed earlier).le rest
  | .donor => false

/-- The physical width frozen at the left endpoint. -/
theorem real_band6_width {c : Band6TerminalCell} (h : (c.rows : ℝ) * real c.lo ≤ bandJoin 6) :
    real c.width = bandJoin 6 - c.rows * real c.lo := by
  change real ((top 6).tsub (NQ.nsmul c.rows c.lo)) = _
  rw [real_tsub, real_top, real_nsmul, max_eq_left (sub_nonneg.mpr h)]

/-- The ordinary slot cap uses the scalar density at the frozen arity. -/
theorem real_band6FrozenRowCap_before {c : Band6TerminalCell} {fixed : Bool} {i : ℕ}
    (hi : i ≠ c.rows - 1) (height : (i : ℝ) * real c.lo ≤ bandJoin 6) :
    real (band6FrozenRowCap c fixed i) =
      real c.hi * scalarDensity residualSmall6 residualLarge6 (real (band6TopCap fixed))
        (scalarArity (real c.lo) (bandJoin 6 - i * real c.lo)) := by
  have har := frozenArity_eq (t := top 6) (a := c.lo) (i := i) (by rwa [real_top])
  rw [real_top] at har
  have hindex : profile6.index = 6 := rfl
  simp [band6FrozenRowCap, Nat.beq_eq, hi, real_mul, frozenDensity, real_clipped, hindex, har,
    scalarDensity, residualSmall6, residualLarge6, profileSmall, profileLarge]

/-- The final slot keeps both the ordinary density cap and the physical strip cap. -/
theorem real_band6FrozenRowCap_last {c : Band6TerminalCell} {fixed : Bool}
    (height : ((c.rows - 1 : ℕ) : ℝ) * real c.lo ≤ bandJoin 6) :
    let h := scalarArity (real c.lo) (bandJoin 6 - ((c.rows - 1 : ℕ) : ℝ) * real c.lo)
    real (band6FrozenRowCap c fixed (c.rows - 1)) =
      min (real c.hi * scalarDensity residualSmall6 residualLarge6 (real (band6TopCap fixed)) h)
        (scalarLast residualSmall6 residualLarge6 (real (band6TopCap fixed))
          (real (band6StripCap fixed)) (real c.hi) (real c.width) h) := by
  have har := frozenArity_eq (t := top 6) (a := c.lo) (i := c.rows - 1) (by rwa [real_top])
  rw [real_top] at har
  have hindex : profile6.index = 6 := rfl
  simp [band6FrozenRowCap, Nat.sub_eq, real_mul, real_min, real_max, real_divNat, frozenDensity,
    real_clipped, hindex, har, scalarDensity, scalarLast, residualSmall6, residualLarge6,
    profileSmall, profileLarge]

/-- The full mass is bounded by the sum of its frozen slot caps. -/
theorem band6FrozenRowSum_sound {c : Band6TerminalCell} {fixed : Bool} {mass : ℕ → ℝ}
    (hrow : ∀ i < c.rows, mass i ≤ real (band6FrozenRowCap c fixed i)) :
    (∑ i ∈ Finset.range c.rows, mass i) ≤ real (band6FrozenRowSum c fixed) := by
  rw [band6FrozenRowSum, real_sumQ, List.map_map, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  exact Finset.sum_le_sum fun i hi => hrow i (Finset.mem_range.mp hi)

/-- The mass outside the word is bounded by the sum of those frozen slot caps. -/
theorem band6FrozenOtherSum_sound {c : Band6TerminalCell} {fixed : Bool} {earlier : ℕ} {mass : ℕ → ℝ}
    (hrow : ∀ i < c.rows, mass i ≤ real (band6FrozenRowCap c fixed i)) :
    (∑ i ∈ (Finset.range (c.rows - 1)).erase earlier, mass i) ≤
      real (band6FrozenOtherSum c fixed earlier) := by
  rw [band6FrozenOtherSum, real_sumQ, List.map_map,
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

/-- A checked ordinary box cap bounds the full mass. -/
theorem band6_plain_slots_le {c : Band6TerminalCell} {fixed : Bool} {cap : NQ} {mass : ℕ → ℝ}
    (hok : (Band6TerminalBranch.plain cap).slotsOK c fixed = true)
    (hrow : ∀ i < c.rows, mass i ≤ real (band6FrozenRowCap c fixed i)) :
    (∑ i ∈ Finset.range c.rows, mass i) ≤ real cap :=
  (band6FrozenRowSum_sound hrow).trans (le_real hok)

/-- A checked word box bounds both selected masses and the sum of the other masses. -/
theorem band6_word_slots_le {c : Band6TerminalCell} {fixed : Bool} {i r h : ℕ}
    {rest L R large small : NQ} {mass : ℕ → ℝ} (hi : i < c.rows) (hrows : 0 < c.rows)
    (hok : (Band6TerminalBranch.word i r h rest L R large small).slotsOK c fixed = true)
    (hrow : ∀ i < c.rows, mass i ≤ real (band6FrozenRowCap c fixed i)) :
    mass i ≤ real L ∧ mass (c.rows - 1) ≤ real R ∧
      (∑ j ∈ (Finset.range (c.rows - 1)).erase i, mass j) ≤ real rest := by
  simp only [Band6TerminalBranch.slotsOK, Bool.and_eq_true] at hok
  exact ⟨(hrow i hi).trans (le_real hok.1.1),
    (hrow _ (by omega)).trans (le_real hok.1.2),
    band6FrozenOtherSum_sound hrow |>.trans (le_real hok.2)⟩

end Erdos361.Certificates.LowBandsResidual
