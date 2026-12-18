module

public import Erdos361.Exact.OuterProfileData
public import Erdos361.Certificates.BandsScalar.RankMain
import all Erdos361.Certificates.BandsScalar.Cover
public import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-!
# A uniform strict bound for the scalar covers

The three terminal alternatives and all cells of a branch use
finitely many strict endpoint inequalities. They remain valid
when the common bound is decreased slightly. The initial
staircase gives a single further inequality, independent of
its number of rows.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Certificates.BandsScalar

private theorem scalar_cell_near {t B l u c : ℝ} {M : ℕ} {cases : List (List ScalarCap)}
    (h : ScalarCellCloses t B l u c M cases) :
    ∀ᶠ y in 𝓝 B, ScalarCellCloses t y l u c M cases := by
  classical
  unfold ScalarCellCloses
  simp only [← List.mem_toFinset, eventually_all_finset]
  intro caps hc
  obtain ⟨p, hp, q, hq, z, hz, hz', hl, hu⟩ := h caps (List.mem_toFinset.mp hc)
  filter_upwards [lt_mem_nhds hl, lt_mem_nhds hu] with y h₁ h₂
  exact ⟨p, List.mem_toFinset.mpr hp, q, List.mem_toFinset.mpr hq, z, hz, hz', h₁, h₂⟩

/-- One common bound works for all positive spacings through the trim,
including spacings with arbitrarily many rows. -/
theorem outer_scalar_gap {k : ℕ} (hk : 2 ≤ k) (W : ScalarBandWitness k)
    {b : Branch} (hb : b ∈ W.branches) :
    ∀ᶠ B in 𝓝 (bandBaseline k), ∀ (a : ℝ) (mass : ℕ → ℝ), 0 < a → a ≤ real b.trim →
      ScalarRowModel k a (profileSmall W.profile) (profileLarge W.profile)
        (real b.cap) (real b.strip) mass →
      ∑ i ∈ Finset.range ⌊bandJoin k / a⌋₊, mass i < B := by
  classical
  have hbs : W.branches.all (branchOK k) = true := List.all_eq_true.mp data_ok _ W.dataMem
  obtain ⟨-, hi, hc⟩ := branchOK_sound (List.all_eq_true.mp hbs b hb)
  have ht := W.branchTrace b hb
  have hcells : ∀ᶠ B in 𝓝 (bandBaseline k), ∀ c ∈ b.cells.toFinset,
      cellOK (top k) (baseline k) b.cap b.strip c = true →
      ScalarCellCloses (bandJoin k) B (real c.lo) (real c.hi) (real c.coeff) c.rows
        ((terminalCaps b.cap b.strip c.small c.large c.tail).map (List.map realCap)) := by
    refine (eventually_all_finset _).mpr fun c _ => ?_
    by_cases h : cellOK (top k) (baseline k) b.cap b.strip c = true
    · obtain ⟨-, -, -, -, hclose⟩ := cellOK_sound h
      rw [real_top, real_baseline] at hclose
      exact (scalar_cell_near hclose).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [lt_mem_nhds hi, hcells] with B hB hclose
  intro a mass ha ha' hrows
  rcases le_or_gt a (real b.start) with hsmall | hlarge
  · obtain ⟨bottom, steps, hb₀, hsteps, hI, hV, hdom⟩ := ht.staircase
    have hstair := sum_scalarRows_le_stair ha hb₀ ht.largeFloor hrows steps hsteps
      (hdom a ha hsmall)
    have hV₀ : 0 ≤ real b.variation := by
      unfold real
      exact_mod_cast b.variation.val_nonneg
    rw [stair_values, ← add_assoc, hI, hV] at hstair
    exact hstair.trans_lt ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hsmall hV₀)).trans_lt hB)
  · obtain ⟨c, hmem, hlo, hhi, hok⟩ := chainOK_cover hc hlarge ha'
    have hfloor := floor_eq_of_cell hok hlo ha hhi
    rw [real_top] at hfloor
    have hcount : 0 < ⌊bandJoin k / a⌋₊ := hfloor ▸ (cellOK_sound hok).1
    obtain ⟨hcoef, hp, hq, hr⟩ := ht.cells c hmem
    have hl₀ : 0 ≤ real c.lo := by
      unfold real
      exact_mod_cast c.lo.val_nonneg
    refine sum_scalarRows_lt_of_cell hk hl₀ ha hlo.le hhi ht.smallAntitone
      ht.largeAntitone hrows hcount ?_
    dsimp only
    rw [hfloor, hcoef, ← map_real_terminalCaps b.cap b.strip c.small c.large c.tail
      _ _ _ hp hq hr]
    exact hclose c (List.mem_toFinset.mpr hmem) hok

end Erdos361.Reciprocal
