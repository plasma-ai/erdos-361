module

public import Erdos361.Certificates.LowBandsResidual.Band6PlainCells
public import Erdos361.UpperBound.Outer.LowBands.Band6FrozenCover
import Mathlib.Tactic.NormNum

/-! # The band-six positive-scale partition -/

@[expose] public section

namespace Erdos361

open Certificates Certificates.LowBandsResidual
open Certificates.BandsScalar (real le_real)

/-- The nonterminal pair and donor intervals in the source cover, in
ascending order. The plain and terminal intervals use their checked tables. -/
def band6RemainingIntervals : List (NQ × NQ) :=
  [(⟨3, 615⟩, ⟨195, 39423⟩),
    (⟨3, 559⟩, ⟨177, 32479⟩),
    (⟨55, 9407⟩, ⟨1, 167⟩),
    (⟨3, 447⟩, ⟨141, 20607⟩),
    (⟨9, 1231⟩, ⟨129, 17247⟩),
    (⟨3, 391⟩, ⟨123, 15679⟩),
    (⟨9, 1119⟩, ⟨99, 12159⟩),
    (⟨99, 12159⟩, ⟨351, 42559⟩),
    (⟨93, 8959⟩, ⟨27, 2559⟩),
    (⟨27, 2559⟩, ⟨3, 279⟩),
    (⟨3, 279⟩, ⟨171, 15679⟩),
    (⟨171, 15679⟩, ⟨87, 7839⟩),
    (⟨87, 7839⟩, ⟨177, 15679⟩),
    (⟨177, 15679⟩, ⟨9, 783⟩),
    (⟨9, 783⟩, ⟨243, 20383⟩),
    (⟨9, 727⟩, ⟨75, 5823⟩),
    (⟨3, 223⟩, ⟨135, 9855⟩),
    (⟨135, 9855⟩, ⟨69, 4927⟩),
    (⟨69, 4927⟩, ⟨141, 9855⟩),
    (⟨141, 9855⟩, ⟨9, 615⟩),
    (⟨9, 615⟩, ⟨27, 1759⟩),
    (⟨27, 1759⟩, ⟨387, 24639⟩),
    (⟨387, 24639⟩, ⟨9, 559⟩),
    (⟨9, 559⟩, ⟨37, 2239⟩),
    (⟨37, 2239⟩, ⟨19, 1119⟩),
    (⟨1, 55⟩, ⟨17, 895⟩),
    (⟨279, 12543⟩, ⟨9, 391⟩),
    (⟨9, 391⟩, ⟨75, 3135⟩),
    (⟨75, 3135⟩, ⟨153, 6271⟩),
    (⟨153, 6271⟩, ⟨39, 1567⟩),
    (⟨3, 111⟩, ⟨9, 319⟩),
    (⟨9, 319⟩, ⟨129, 4479⟩),
    (⟨33, 447⟩, ⟨69, 895⟩),
    (⟨69, 895⟩, ⟨9, 111⟩)]

private inductive Band6IntervalRef
  | plain (index : ℕ)
  | terminal (index : ℕ)
  | remaining (index : ℕ)

private def band6IntervalOrder : List Band6IntervalRef :=
  [.plain 0, .plain 1, .plain 2, .plain 3, .plain 4, .plain 5, .plain 6,
    .plain 7, .plain 8, .plain 9, .plain 10, .plain 11, .plain 12, .plain 13,
    .plain 14, .plain 15, .plain 16, .plain 17, .plain 18, .plain 19, .plain 20,
    .plain 21, .plain 22, .plain 23, .plain 24, .plain 25, .plain 26, .plain 27,
    .plain 28, .plain 29, .plain 30, .plain 31, .plain 32, .plain 33, .plain 34,
    .plain 35, .plain 36, .plain 37, .plain 38, .plain 39, .plain 40, .plain 41,
    .plain 42, .plain 43, .plain 44, .plain 45, .plain 46, .plain 47, .plain 48,
    .plain 49, .plain 50, .plain 51, .plain 52, .plain 53, .plain 54, .plain 55,
    .plain 56, .plain 57, .plain 58, .plain 59, .plain 60, .plain 61, .plain 62,
    .terminal 0, .plain 63, .plain 64, .plain 65, .plain 66, .terminal 1, .plain 67,
    .plain 68, .terminal 2, .terminal 3, .plain 69, .plain 70, .plain 71, .plain 72,
    .plain 73, .plain 74, .plain 75, .terminal 4, .terminal 5, .terminal 6, .plain 76,
    .plain 77, .terminal 7, .terminal 8, .terminal 9, .plain 78, .terminal 10, .terminal 11,
    .plain 79, .terminal 12, .terminal 13, .terminal 14, .terminal 15, .plain 80, .plain 81,
    .terminal 16, .plain 82, .terminal 17, .plain 83, .terminal 18, .remaining 0, .terminal 19,
    .terminal 20, .plain 84, .terminal 21, .remaining 1, .terminal 22, .plain 85, .terminal 23,
    .terminal 24, .remaining 2, .plain 86, .terminal 25, .plain 87, .terminal 26, .plain 88,
    .terminal 27, .remaining 3, .terminal 28, .terminal 29, .terminal 30, .remaining 4, .terminal 31,
    .plain 89, .remaining 5, .terminal 32, .remaining 6, .remaining 7, .terminal 33, .plain 90,
    .terminal 34, .terminal 35, .plain 91, .terminal 36, .terminal 37, .terminal 38, .plain 92,
    .plain 93, .remaining 8, .remaining 9, .remaining 10, .remaining 11, .remaining 12, .remaining 13,
    .remaining 14, .terminal 39, .remaining 15, .terminal 40, .remaining 16, .remaining 17, .remaining 18,
    .remaining 19, .remaining 20, .remaining 21, .remaining 22, .remaining 23, .remaining 24, .terminal 41,
    .remaining 25, .terminal 42, .plain 94, .plain 95, .terminal 43, .terminal 44, .remaining 26,
    .remaining 27, .remaining 28, .remaining 29, .terminal 45, .terminal 46, .remaining 30, .remaining 31,
    .terminal 47, .terminal 48, .terminal 49, .terminal 50, .terminal 51, .plain 96, .plain 97,
    .plain 98, .terminal 52, .terminal 53, .plain 99, .plain 100, .terminal 54, .terminal 55,
    .terminal 56, .plain 101, .terminal 57, .terminal 58, .remaining 32, .remaining 33, .plain 102]

private def band6IntervalAt : Band6IntervalRef → Option (NQ × NQ)
  | .plain i => band6PlainCells[i]?.map fun c => (c.lo, c.hi)
  | .terminal i => band6TerminalCells[i]?.map fun c => (c.lo, c.hi)
  | .remaining i => band6RemainingIntervals[i]?

private def band6PositiveIntervals : List (NQ × NQ) :=
  band6IntervalOrder.filterMap band6IntervalAt

private def band6IntervalChain (finish : NQ) : NQ → List (NQ × NQ) → Bool
  | left, [] => left.le finish && finish.le left
  | left, (lo, hi) :: rest => left.le lo && lo.le left && lo.lt hi &&
      band6IntervalChain finish hi rest

set_option maxRecDepth 10000 in
private theorem band6PositiveIntervals_checked :
    band6IntervalChain (NQ.ofFrac 1 10) (NQ.ofFrac 9 7168) band6PositiveIntervals = true := by
  decide +kernel

private theorem band6IntervalChain_cover {a : ℝ} {finish : NQ} (ha : a ≤ real finish) :
    ∀ {left : NQ} {cells : List (NQ × NQ)}, real left < a →
      band6IntervalChain finish left cells = true →
      ∃ c ∈ cells, real c.1 < a ∧ a ≤ real c.2 := by
  intro left cells
  induction cells generalizing left with
  | nil =>
    intro hlo hok
    simp only [band6IntervalChain, Bool.and_eq_true] at hok
    exact ((ha.trans (le_real hok.2)).not_gt hlo).elim
  | cons c cs ih =>
    rcases c with ⟨lo, hi⟩
    intro hlo hok
    simp only [band6IntervalChain, Bool.and_eq_true] at hok
    have hlo' : real lo < a := (le_real hok.1.1.2).trans_lt hlo
    rcases le_or_gt a (real hi) with ha' | ha'
    · exact ⟨(lo, hi), List.mem_cons_self, hlo', ha'⟩
    · obtain ⟨c, hc, hcl, hch⟩ := ih ha' hok.2
      exact ⟨c, List.mem_cons_of_mem _ hc, hcl, hch⟩

/-- The two checked tables and the remaining intervals cover every scale
above the staircase cutoff through the band-six trim. -/
theorem band6_positiveScale_cases {a : ℝ} (ha : 9 / 7168 < a) (ha' : a ≤ 1 / 10) :
    (∃ c ∈ band6PlainCells, real c.lo < a ∧ a ≤ real c.hi) ∨
      (∃ c ∈ band6TerminalCells, real c.lo < a ∧ a ≤ real c.hi) ∨
      (∃ c ∈ band6RemainingIntervals, real c.1 < a ∧ a ≤ real c.2) := by
  have h0 : real (NQ.ofFrac 9 7168) < a := by simpa [real, NQ.val_ofFrac] using ha
  have h1 : a ≤ real (NQ.ofFrac 1 10) := by simpa [real, NQ.val_ofFrac] using ha'
  obtain ⟨c, hc, hlo, hhi⟩ := band6IntervalChain_cover h1 h0 band6PositiveIntervals_checked
  obtain ⟨ref, _, href⟩ := List.mem_filterMap.mp hc
  cases ref with
  | plain i =>
    simp only [band6IntervalAt, Option.map_eq_some_iff] at href
    obtain ⟨b, hb, rfl⟩ := href
    exact Or.inl ⟨b, List.mem_of_getElem? hb, hlo, hhi⟩
  | terminal i =>
    simp only [band6IntervalAt, Option.map_eq_some_iff] at href
    obtain ⟨b, hb, rfl⟩ := href
    exact Or.inr (Or.inl ⟨b, List.mem_of_getElem? hb, hlo, hhi⟩)
  | remaining i =>
    exact Or.inr (Or.inr ⟨c, List.mem_of_getElem? href, hlo, hhi⟩)

/-- The recorded plain and terminal cells follow from the physical models.
Only the other positive-scale intervals need to be supplied. -/
theorem band6_positive_rows_le {a : ℝ} {D : ℕ} {mass : ℕ → ℝ} {fixed : Bool}
    (ha : 9 / 7168 < a) (ha' : a ≤ 1 / 10) (hnonneg : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 6 a residualSmall6 residualLarge6 (real (band6TopCap fixed))
      (real (band6StripCap fixed)) mass)
    (hmodel : ScalarTerminalMixedRows 6 420 32 D a mass)
    (hremaining : ∀ c ∈ band6RemainingIntervals, real c.1 < a → a ≤ real c.2 →
      ∑ j ∈ Finset.range ⌊bandJoin 6 / a⌋₊, mass j ≤ 1 / 56) :
    ∑ j ∈ Finset.range ⌊bandJoin 6 / a⌋₊, mass j ≤ 1 / 56 := by
  have ha0 : 0 < a := (by norm_num : (0 : ℝ) < 9 / 7168).trans ha
  rcases band6_positiveScale_cases ha ha' with ⟨c, hc, hlo, hhi⟩ | ⟨c, hc, hlo, hhi⟩ |
    ⟨c, hc, hlo, hhi⟩
  · have hcheck := band6PlainCells_geometry hc
    rw [band6Terminal_floor hcheck ha0 hlo hhi]
    have h := band6PlainCells_mass_le hc fixed
      (fun i hi => band6_frozen_row_le hcheck ha0 hlo hhi hm (i := i) hi)
    simpa [real, NQ.val_ofFrac] using h
  · exact band6Terminal_cell_le hc ha0 hlo hhi hnonneg hm hmodel
  · exact hremaining c hc hlo hhi

end Erdos361
