module

public import Mathlib.Analysis.SpecificLimits.Basic
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A uniform neighborhood of a reciprocal

Failure at every width gives a sequence of counterexamples approaching
the reciprocal. Extend the chosen endpoints to every target using the
ordinary reciprocal floor between successive counterexamples.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

private theorem band_floor_limit {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => ((n / k : ℕ) : ℝ) / n) atTop (𝓝 (1 / (k : ℝ))) := by
  apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
  refine Eventually.of_forall fun n => ?_
  have hle := Shared.abs_floor_sub_le (show 0 ≤ 1 / (k : ℝ) by positivity) n
  have hdiv : ⌊1 / (k : ℝ) * n⌋₊ = n / k := by
    rw [one_div, mul_comm, ← div_eq_mul_inv, Nat.floor_div_eq_div]
  rwa [hdiv] at hle

/-- A conclusion valid eventually along every sequence approaching 1/k
holds uniformly in some fixed neighborhood of 1/k. -/
theorem band_uniform_both {k : ℕ} {P : ℕ → ℕ → Prop} (hk : 0 < k)
    (h : ∀ M : ℕ → ℕ, Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (1 / (k : ℝ))) →
      ∀ᶠ n in atTop, P n (M n)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (1 / (k : ℝ) - δ) * n ≤ (m : ℝ) →
      (m : ℝ) ≤ (1 / (k : ℝ) + δ) * n → P n m := by
  classical
  let c := 1 / (k : ℝ)
  by_contra hbad
  have hex (j : ℕ) : ∃ n m : ℕ, j ≤ n ∧
      (c - 1 / ((j + 1 : ℕ) : ℝ)) * n ≤ (m : ℝ) ∧
      (m : ℝ) ≤ (c + 1 / ((j + 1 : ℕ) : ℝ)) * n ∧ ¬ P n m := by
    by_contra! hnone
    refine hbad ⟨1 / ((j + 1 : ℕ) : ℝ), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop j] with n hn
    exact fun m hm hu => hnone n m hn hm hu
  choose n m hn hl hu hp using hex
  obtain ⟨φ, hφ, hN⟩ := strictMono_subseq_of_id_le hn
  let N := n ∘ φ
  let M := Function.extend N (m ∘ φ) (fun x => x / k)
  have hhit (i : ℕ) : M (N i) = m (φ i) := hN.injective.extend_apply _ _ _
  have hmiss (x : ℕ) (hx : ¬∃ i, N i = x) : M x = x / k :=
    Function.extend_apply' _ _ _ hx
  have hsucc : Tendsto (fun i => φ i + 1) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_succ (φ i)) hφ.tendsto_atTop
  have hlim := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hsucc
  have hM : Tendsto (fun x => (M x : ℝ) / x) atTop (𝓝 c) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨i, hi⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
    filter_upwards [Metric.tendsto_nhds.mp (band_floor_limit hk) ε hε,
      eventually_ge_atTop (N i), eventually_gt_atTop 0] with x hx hix hxpos
    by_cases hmem : ∃ j, N j = x
    · obtain ⟨j, rfl⟩ := hmem
      rw [hhit, Real.dist_eq]
      have hlo := (le_div_iff₀ (Nat.cast_pos.mpr hxpos)).mpr (hl (φ j))
      have hhi := (div_le_iff₀ (Nat.cast_pos.mpr hxpos)).mpr (hu (φ j))
      refine lt_of_le_of_lt ?_ (hi j (hN.le_iff_le.mp hix))
      simp only [Function.comp_apply, N] at *
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rwa [hmiss x hmem]
  obtain ⟨i, hi⟩ := (hN.tendsto_atTop.eventually (h M hM)).exists
  rw [hhit] at hi
  exact hp (φ i) hi

/-- The same conclusion holds throughout a right neighborhood including
the rounded reciprocal endpoint. -/
theorem band_uniform {k : ℕ} {P : ℕ → ℕ → Prop} (hk : 0 < k)
    (h : ∀ M : ℕ → ℕ, Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (1 / (k : ℝ))) →
      ∀ᶠ n in atTop, P n (M n)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n / k ≤ m →
      (m : ℝ) ≤ (1 / (k : ℝ) + δ) * n → P n m := by
  obtain ⟨δ, hδ, hP⟩ := band_uniform_both hk h
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hP, (band_floor_limit hk).eventually (lt_mem_nhds (sub_lt_self _ hδ)),
    eventually_gt_atTop 0] with n hn hlo hpos
  intro m hm
  exact hn m (((lt_div_iff₀ (Nat.cast_pos.mpr hpos)).mp hlo).le.trans (Nat.cast_le.mpr hm))

end Erdos361.Reciprocal
