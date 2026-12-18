module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Scalar and rank inequalities for conductor exclusions -/

@[expose] public section

open scoped BigOperators

namespace Erdos361

open Shared
open OpenMathAgents (sumFinset mem_sumFinset_iff)

/-- **Order-eight mass bound.** The short and fourth-word rows leave two pairs of allowable
nonzero labels, with at most one surviving label per pair. -/
theorem orderEightConductorMass {s w : ℝ} {μ : ZMod 8 → ℝ}
    (hs : 1 / 4 ≤ s) (hw : 0 ≤ w) (hzero : μ 0 = s - w) (hμ : ∀ r, 0 ≤ μ r)
    (hsingle : μ 4 = 0)
    (hpair : ∀ r t, r ≠ 0 → t ≠ 0 → r + t = 4 → ¬ (0 < μ r ∧ 0 < μ t))
    (hfour : ∀ r, 4 * r = 4 → 0 < μ r → 4 * μ r ≤ w + 4 * s - 1) :
    ∑ r : ZMod 8, μ r ≤ 3 * s - 1 / 2 := by
  have h2 := hpair 2 2 (by decide) (by decide) (by decide)
  have h6 := hpair 6 6 (by decide) (by decide) (by decide)
  have h2zero : μ 2 = 0 := le_antisymm (le_of_not_gt fun h => h2 ⟨h, h⟩) (hμ 2)
  have h6zero : μ 6 = 0 := le_antisymm (le_of_not_gt fun h => h6 ⟨h, h⟩) (hμ 6)
  have htwo (r t : ZMod 8) (hr : r ≠ 0) (ht : t ≠ 0) (hsum : r + t = 4)
      (hrfour : 4 * r = 4) (htfour : 4 * t = 4) : μ r + μ t ≤ s - (1 - w) / 4 := by
    by_cases hrpos : 0 < μ r
    · have htzero : μ t ≤ 0 := le_of_not_gt fun htpos => hpair r t hr ht hsum ⟨hrpos, htpos⟩
      linarith [hfour r hrfour hrpos]
    · have hrzero : μ r ≤ 0 := le_of_not_gt hrpos
      by_cases htpos : 0 < μ t
      · linarith [hfour t htfour htpos]
      · linarith [le_of_not_gt htpos]
  have h13 := htwo 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h57 := htwo 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have huniv : (Finset.univ : Finset (ZMod 8)) = {0, 1, 2, 3, 4, 5, 6, 7} := by decide +kernel
  rw [huniv]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  linarith

/-- **Scalar maximization.** The order-nine envelope is maximized at zero or the pair width `T`,
and is nonincreasing in the weight of the singleton rows. -/
theorem orderNineConductorEnvelope {s A A₀ T w : ℝ} {H k : ℕ}
    (hA₀ : A₀ ≤ A) (hA : A ≤ 1) (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hw : 0 ≤ w) :
    (k + 1) * s - A + (A - 1) * w + (H + 1 / 2) * min w T ≤
      (k + 1) * s - A₀ + max 0 (H + A₀ - 1 / 2) * T := by
  have hmin : 0 ≤ min w T := le_min hw hT
  have h1 := mul_le_mul_of_nonpos_left (min_le_left w T) (sub_nonpos.mpr hA)
  have h2 : ((H : ℝ) + A - 1 / 2) * min w T ≤ max 0 (H + A - 1 / 2) * T := by
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hmin).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (le_max_left _ _))
  have h3 : max 0 ((H : ℝ) + A - 1 / 2) ≤ max 0 (H + A₀ - 1 / 2) + (A - A₀) := by
    apply max_le
    · exact add_nonneg (le_max_left _ _) (sub_nonneg.mpr hA₀)
    · linarith [le_max_right 0 ((H : ℝ) + A₀ - 1 / 2)]
  have h4 := mul_le_mul_of_nonneg_right h3 hT
  have h5 := mul_le_mul_of_nonneg_left hT₁ (sub_nonneg.mpr hA₀)
  nlinarith only [h1, h2, h4, h5]

/-- **Rank inequality.** If every word supplying `b` costs one, a word of rank thresholds whose
ranks sum to at least `p - 1` costs one as well. Each supplied set of small labels contains zero
and at least `j i` further labels. -/
theorem one_le_cost_of_primeRankWord {p k : ℕ} [Fact p.Prime] (A : Fin k → Finset (ZMod p))
    (b : ZMod p) (j : Fin k → ℕ) (δ : ZMod p → ℝ) (v : Fin k → ℝ)
    (hk : 1 ≤ k) (hzero : ∀ i, 0 ∈ A i) (hcard : ∀ i, j i + 1 ≤ (A i).card)
    (hrank : p - 1 ≤ ∑ i, j i) (hcost : ∀ i, ∀ r ∈ A i, δ r ≤ v i)
    (hword : ∀ r : Fin k → ZMod p, ∑ i, r i = b → 1 ≤ ∑ i, δ (r i)) :
    1 ≤ ∑ i, v i := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hcard i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hsum
  have hgrowth := cauchyDavenportMulti p k A hk (fun i => ⟨0, hzero i⟩)
  have hsize : p ≤ (sumFinset A).card := by
    rw [min_eq_left (by omega)] at hgrowth
    exact hgrowth
  have hall : sumFinset A = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [ZMod.card p]
    exact le_antisymm (by simpa only [ZMod.card p] using Finset.card_le_univ (sumFinset A)) hsize
  have hb : b ∈ sumFinset A := by rw [hall]; exact Finset.mem_univ b
  obtain ⟨r, hr, hsumr⟩ := (mem_sumFinset_iff A b).mp hb
  exact (hword r hsumr).trans (Finset.sum_le_sum fun i _ => hcost i (r i) (hr i))

/-- **Endpoint ceiling.** The mass bound obtained from the prime-order rank inequality is affine
in the vacancy of the zero class. -/
theorem primeConductorEnvelope {s L C w : ℝ} {J : ℕ} (hw : 0 ≤ w) (hwC : w ≤ C) :
    (J + 1) * s - L + (L - 1) * w ≤
      max ((J + 1) * s - L) ((J + 1) * s - L + (L - 1) * C) := by
  by_cases hL : 1 ≤ L
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hwC (sub_nonneg.mpr hL))).trans
      (le_max_right _ _)
  · have hmul := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hL)) hw
    exact (by linarith only [hmul] : (J + 1) * s - L + (L - 1) * w ≤ (J + 1) * s - L).trans
      (le_max_left _ _)

end Erdos361
