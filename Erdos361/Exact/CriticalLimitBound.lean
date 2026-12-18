module

public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Finite room for a vanishing relative error -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- Compare absent model terms with discarded points and outsiders. -/
theorem model_holes {A B C D : Finset ℕ} (hBA : B ⊆ A) (hBC : B ⊆ C)
    (hD : D.card ≤ A.card) :
    (D \ A).card ≤ A.card - B.card + (C \ D).card := by
  have h1 : D \ A ⊆ D \ B := Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hBA
  have h2 : B \ D ⊆ C \ D := Finset.sdiff_subset_sdiff hBC (Finset.Subset.refl _)
  have hcount : (D \ B).card + B.card = (B \ D).card + D.card := by
    rw [Finset.card_sdiff_add_card, Finset.card_sdiff_add_card, Finset.union_comm]
  have hc1 := Finset.card_le_card h1
  have hc2 := Finset.card_le_card h2
  omega

/-- A set at least as large as the model misses only o(n) model terms
when its core loses o(n) points and has o(n) outsiders. -/
theorem model_holes_limit {U : Ultrafilter ℕ} {A B C D : ℕ → Finset ℕ}
    (hcard : ∀ᶠ n in (U : Filter ℕ), (D n).card ≤ (A n).card)
    (hsub : ∀ᶠ n in (U : Filter ℕ), B n ⊆ A n ∧ B n ⊆ C n)
    (hloss : Tendsto (fun n => (((A n).card : ℝ) - (B n).card) / n) U (𝓝 0))
    (hout : Tendsto (fun n => ((C n \ D n).card : ℝ) / n) U (𝓝 0)) :
    Tendsto (fun n => ((D n \ A n).card : ℝ) / n) U (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro ε hε
    exact Eventually.of_forall fun n =>
      hε.trans_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg n))
  · intro ε hε
    have h := hloss.add hout
    rw [zero_add] at h
    filter_upwards [hcard, hsub, h.eventually (gt_mem_nhds hε)] with n hD hB hsmall
    apply lt_of_le_of_lt _ hsmall
    rw [← add_div, ← Nat.cast_sub (Finset.card_le_card hB.1), ← Nat.cast_add]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (model_holes hB.1 hB.2 hD)) (Nat.cast_nonneg n)

/-- Any fixed linear overhead on a sublinear error fits inside the cutoff n/k. -/
theorem eventual_linear_bound {U : Ultrafilter ℕ} {k : ℕ} {f : ℕ → ℕ}
    (hk : 0 < k) (hU : (U : Filter ℕ) ≤ atTop)
    (hf : Tendsto (fun n => (f n : ℝ) / n) U (𝓝 0)) (c d : ℕ) :
    ∀ᶠ n in (U : Filter ℕ), c * f n + d ≤ n / k := by
  let m := 2 * (k * c) + 1
  have hm : 0 < (m : ℝ) := by unfold m; positivity
  filter_upwards [hU (eventually_gt_atTop 0), hU (eventually_ge_atTop (2 * (k * d))),
    hf.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / m by positivity))] with n hn hd h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmul : m * f n ≤ n := by
    have h' := (div_lt_div_iff₀ hn' hm).mp h
    rw [one_mul, mul_comm] at h'
    exact_mod_cast h'.le
  apply (Nat.le_div_iff_mul_le hk).mpr
  unfold m at hmul
  linarith only [hmul, hd, Nat.zero_le (f n)]

end Erdos361.Reciprocal
