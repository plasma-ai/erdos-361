module

public import Erdos361.Certificates.BandsScalar.Sound
public import Erdos361.UpperBound.Outer.Bands.ScalarTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transfer a passing affine cover to the scalar row estimates -/

@[expose] public section

namespace Erdos361.Certificates.BandsScalar

/-- The row inequalities to which the checked arithmetic applies. The finite trace identifies
the frozen quantities in every cell and the integral and variation of one staircase. -/
structure BranchTrace (k : ℕ) (b : Branch) (P L : ℕ → ℝ) : Prop where
  /-- The small-quotient density decreases with arity. -/
  smallAntitone : Antitone P
  /-- The large-quotient density decreases with arity. -/
  largeAntitone : Antitone L
  /-- The large-quotient density also bounds the diverging-index case for a rectangle. -/
  largeFloor : ∀ h, 0 ≤ L h ∧ 1 / (h : ℝ) ≤ L h
  /-- The frozen coefficient sum and terminal caps in each literal cell. -/
  cells : ∀ c ∈ b.cells,
    let top₀ := bandJoin k
    let h := scalarArity (real c.lo) (top₀ - ((c.rows - 1 : ℕ) : ℝ) * real c.lo)
    scalarCellCoeff top₀ (real c.lo) (real b.cap) c.rows P L = real c.coeff ∧
      P h = real c.small ∧ L h = real c.large ∧ 1 / (h : ℝ) = real c.tail
  /-- The monotone staircase and its exact affine estimate on the initial interval. -/
  staircase : ∃ bottom : ℝ, ∃ steps : List (ℝ × ℝ),
    0 ≤ bottom ∧ (∀ p ∈ steps, p.1 ≤ bandJoin k ∧ 0 ≤ p.2) ∧
      bandJoin k * bottom + (steps.map fun p => (bandJoin k - p.1) * p.2).sum =
        real b.integral ∧
      (steps.map Prod.snd).sum = real b.variation ∧
      ∀ a, 0 < a → a ≤ real b.start → ∀ t ∈ Set.Ioc (0 : ℝ) (bandJoin k),
        scalarDensity P L (real b.cap) (scalarArity a t) ≤ scalarStair bottom steps t

private theorem map_real_terminalCaps (cap strip small large tail : NQ) (P L : ℕ → ℝ) (h : ℕ)
    (hp : P h = real small) (hq : L h = real large) (hr : 1 / (h : ℝ) = real tail) :
    (terminalCaps cap strip small large tail).map (List.map realCap) =
      scalarCellCaps P L (real cap) (real strip) h := by
  simp [terminalCaps, realCap, scalarCellCaps, hp, hq, hr, real, NQ.val_ofNat, NQ.val_divNat]

private theorem stair_values (top₀ a : ℝ) (steps : List (ℝ × ℝ)) :
    (steps.map fun p => (top₀ - p.1 + a) * p.2).sum =
      (steps.map fun p => (top₀ - p.1) * p.2).sum + a * (steps.map Prod.snd).sum := by
  induction steps with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- A passing branch bounds every scalar row model whose coefficients and initial
staircase have the asserted values. -/
theorem branch_rows_lt {k : ℕ} {b : Branch} {P L : ℕ → ℝ} {a : ℝ} {mass : ℕ → ℝ}
    (hk : 2 ≤ k) (ha : 0 < a) (ha' : a ≤ real b.trim) (hdata : branchOK k b = true)
    (htrace : BranchTrace k b P L)
    (hrows : ScalarRowModel k a P L (real b.cap) (real b.strip) mass) :
    ∑ i ∈ Finset.range ⌊bandJoin k / a⌋₊, mass i < bandBaseline k := by
  obtain ⟨_, hinitial, hchain⟩ := branchOK_sound hdata
  rcases le_or_gt a (real b.start) with hsmall | hlarge
  · obtain ⟨bottom, steps, hb, hsteps, hI, hV, hdom⟩ := htrace.staircase
    have hstair := sum_scalarRows_le_stair ha hb htrace.largeFloor hrows steps hsteps
      (hdom a ha hsmall)
    have hV₀ : 0 ≤ real b.variation := by
      unfold real
      exact_mod_cast b.variation.val_nonneg
    rw [stair_values, ← add_assoc, hI, hV] at hstair
    exact hstair.trans_lt ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hsmall hV₀)).trans_lt
      hinitial)
  · obtain ⟨c, hc, hlo, hhi, hok⟩ := chainOK_cover hchain hlarge ha'
    have hfloor := floor_eq_of_cell hok hlo ha hhi
    rw [real_top] at hfloor
    obtain ⟨hcount, _, _, _, hclose⟩ := cellOK_sound hok
    have hcount' : 0 < ⌊bandJoin k / a⌋₊ := hfloor ▸ hcount
    obtain ⟨hcoef, hp, hq, hr⟩ := htrace.cells c hc
    have hl₀ : 0 ≤ real c.lo := by
      unfold real
      exact_mod_cast c.lo.val_nonneg
    refine sum_scalarRows_lt_of_cell hk hl₀ ha hlo.le hhi htrace.smallAntitone
      htrace.largeAntitone hrows hcount' ?_
    dsimp only
    rw [hfloor, hcoef]
    rw [real_top, real_baseline, map_real_terminalCaps b.cap b.strip c.small c.large c.tail
      P L _ hp hq hr] at hclose
    exact hclose

end Erdos361.Certificates.BandsScalar
