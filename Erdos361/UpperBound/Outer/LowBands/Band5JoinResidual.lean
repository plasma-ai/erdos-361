module

public import Erdos361.UpperBound.Outer.LowBands.Band5RecordedResidual
public import Erdos361.UpperBound.Outer.LowBands.Band5DonorClosure
import Erdos361.UpperBound.Outer.LowBands.Band9Residual
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The band-five join residual after the physical donor argument -/

@[expose] public section

open Filter

namespace Erdos361

open Certificates Certificates.LowBandsResidual
open Certificates.BandsScalar (real le_real)
open Certificates.LowBandsDense (Support)

private def sameBand5Interval (c d : Band5TerminalCell) : Bool :=
  c.lo.le d.lo && d.lo.le c.lo && c.hi.le d.hi && d.hi.le c.hi && Nat.beq c.rows d.rows

set_option maxRecDepth 10000 in
private theorem band5DivergingCells_donorFloors : band5DivergingCells.all (fun c =>
    match c.proof with
    | .uncovered => band5DonorFloors.any (fun d => sameBand5Interval c.cell d.cell)
    | _ => true) = true := by
  decide +kernel

/-- The donor bound covers each interval outside the diverging row comparison. -/
theorem band5_donorFloor_of_uncovered {c : Band5Cell} (hc : c ∈ band5DivergingCells)
    (hopen : c.proof = .uncovered) :
    ∃ d ∈ band5DonorFloors, real c.cell.lo = real d.cell.lo ∧ real c.cell.hi = real d.cell.hi := by
  have h := List.all_eq_true.mp band5DivergingCells_donorFloors c hc
  rw [hopen] at h
  obtain ⟨d, hd, he⟩ := List.any_eq_true.mp h
  simp only [sameBand5Interval, Bool.and_eq_true] at he
  exact ⟨d, hd, le_antisymm (le_real he.1.1.1.1) (le_real he.1.1.1.2),
    le_antisymm (le_real he.1.1.2) (le_real he.1.2)⟩

/-- The band-five residual join estimate follows from the remaining fixed top row cases. -/
theorem band5_residual_le_of_fixedRows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hn : ∀ᶠ n : ℕ in U, 420 ∣ n) (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (htop : ∀ᶠ n : ℕ in U, ∃ d, 52 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      Support d 5 (rowResidues (S n) d ⌊bandJoin 5 * n⌋₊))
    (hfib : ∀ d, 0 < d → d < 38 → ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) → ¬ d ∣ n →
      ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d
        ⌊bandJoin 5 * n⌋₊ r).card ≤ leastPositive (S n) / d)
    (hfixed : ∀ D : ℕ, 1 ≤ D → ∀ᶠ n : ℕ in U, ∀ c ∈ band5FixedCells, c.proof = .uncovered →
      real c.cell.lo < (leastPositive (S n) : ℝ) / n → (leastPositive (S n) : ℝ) / n ≤ real c.cell.hi →
      ∑ i ∈ Finset.range ⌊bandJoin 5 / ((leastPositive (S n) : ℝ) / n)⌋₊,
        correctedBandRowMass (S n) 5 n (leastPositive (S n)) ⌊bandJoin 5 * n⌋₊ D i ≤ bandBaseline 5) :
    P (4 / 21) ≤ 1 / 42 := by
  by_contra! hbig
  apply hbig.not_ge
  have hfibs : ∀ᶠ n : ℕ in U, ∀ d ∈ Finset.range 38, 0 < d → d ∣ leastPositive (S n) →
      ¬ d ∣ n → ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d
        ⌊bandJoin 5 * n⌋₊ r).card ≤ leastPositive (S n) / d := by
    refine (eventually_all_finset _).mpr fun d hd => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · exact Eventually.of_forall fun n h => absurd h (lt_irrefl 0)
    · exact (hfib d hd0 (Finset.mem_range.mp hd)).mono fun n h _ => h
  have hdonors := band5_eventually_below_donorFloors hP hn hx hbig
  refine band5_residual_le_of_eventually_prefix hP (D₀ := 0) fun D hD _ => ?_
  filter_upwards [hP.omits, hP.le_atTop (eventually_gt_atTop 0), hn, hx, htop, hfibs,
    hfixed D hD, hdonors] with n hmiss hn0 hdiv hx0 ⟨d, hd, hdx, hdn, hsup⟩ hfibn hfixn hdon
  set x := leastPositive (S n)
  have hxS : x ∈ S n := leastPositive_mem hx0
  have hmin (y : ℕ) (hy : y ∈ S n) (hy0 : 0 < y) : x ≤ y := Nat.sInf_le ⟨hy0, hy⟩
  have hsparse := sparsePhases_of_fibers (n := n) (E := ⌊bandJoin 5 * n⌋₊) (J := 38) hx0 hxS
    fun q hq hq38 => hfibn q (Finset.mem_range.mpr hq38) hq
  by_cases hdD : d < D
  · exact semigroupPrefixCard_le_band5_of_remainingRows true hn0 hx0 hxS hmin hmiss hD hdiv hsparse
      hd hdx hsup hdn hdD hfixn
  · refine semigroupPrefixCard_le_band5_of_remainingRows false hn0 hx0 hxS hmin hmiss hD hdiv hsparse
      hd hdx hsup hdn (le_of_not_gt hdD) ?_
    intro c hc hopen hlo hhi
    obtain ⟨f, hf, hl, hu⟩ := band5_donorFloor_of_uncovered hc hopen
    have hlo' : real f.cell.lo < (x : ℝ) / n := hl ▸ hlo
    have hhi' : (x : ℝ) / n ≤ real f.cell.hi := hu ▸ hhi
    obtain ⟨hrows, hterminal⟩ := band5_scalarModels false hn0 hx0 hxS hmin hmiss hD hdiv hsparse
      hd hdx hsup hdn (le_of_not_gt hdD)
    refine le_of_not_gt fun hsum => ?_
    have habove := band5_donorFloor_lt hf (by positivity) hlo' hhi' hterminal
      (fun _ => le_max_left _ _) hrows hsum
    exact habove.not_ge (hdon f hf hlo' hhi' D).le

set_option maxRecDepth 10000 in
private theorem band5FixedCells_closed : band5FixedCells.all (fun c =>
    match c.proof with
    | .uncovered => false
    | _ => true) = true := by
  decide +kernel

/-- **The band-five residual comparison.** On multiples of 420, a missing top order of at least
52 and sparse fibers at each missing order up to 37 give the baseline at the join. -/
theorem band5_residual_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hn : ∀ᶠ n : ℕ in U, 420 ∣ n) (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (htop : ∀ᶠ n : ℕ in U, ∃ d, 52 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      Support d 5 (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊))
    (hfib : ∀ d, 0 < d → d < 38 → ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) → ¬ d ∣ n →
      ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d
        ⌊(4 / 21 : ℝ) * n⌋₊ r).card ≤ leastPositive (S n) / d) :
    P (4 / 21) ≤ 1 / 42 := by
  have hjoin : bandJoin 5 = 4 / 21 := by norm_num [bandJoin, bandBaseline]
  rw [← hjoin] at htop hfib
  refine band5_residual_le_of_fixedRows hP hn hx htop hfib fun _ _ => ?_
  refine Eventually.of_forall fun _ c hc hopen _ _ => False.elim ?_
  have h := List.all_eq_true.mp band5FixedCells_closed c hc
  simp [hopen] at h

end Erdos361
