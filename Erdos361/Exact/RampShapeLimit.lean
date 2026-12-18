module

public import Erdos361.Exact.CriticalLimitBound
public import Erdos361.UpperBound.Shared.Basic
public import Erdos361.Reciprocal.Lower
import Erdos361.Exact.RampShapeModel
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Transfer the two-class conclusion back to the original prefix

The monoid model at one third restricts to the ramp at every smaller
endpoint. A competitive set misses at most the number of discarded
core points plus the number of core points outside the model.
-/

@[expose] public section

open Filter Topology
open scoped Classical

namespace Erdos361.Reciprocal

private theorem ramp_restrict {n M : ℕ} {S : AddSubmonoid ℕ} (hM : M ≤ n / 3) :
    ((Finset.Icc 1 M).filter (· ∈ S)) \
        (multiplesInInterval M 5 ∪ ((Finset.Ioc (n / 4) M).filter fun x => 5 ∣ x + n)) ⊆
      ((Finset.Icc 1 (n / 3)).filter (· ∈ S)) \
        (multiplesInInterval (n / 3) 5 ∪
          ((Finset.Ioc (n / 4) (n / 3)).filter fun x => 5 ∣ x + n)) := by
  intro x hx
  obtain ⟨hx, hout⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hi, hs⟩ := Finset.mem_filter.mp hx
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hl, hu.trans hM⟩, hs⟩, fun h => hout ?_⟩
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp h
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y,
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hy).1, by omega⟩, heq⟩)
  · obtain ⟨hx', hd⟩ := Finset.mem_filter.mp h
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hx').1, hu⟩, hd⟩)

/-- The original set misses only a vanishing fraction of both progressions. -/
theorem ramp_mixed_limit {U : Ultrafilter ℕ} {M : ℕ → ℕ} {S : ℕ → AddSubmonoid ℕ}
    {A B : ℕ → Finset ℕ} (hM : ∀ᶠ n in (U : Filter ℕ), M n ≤ n / 3)
    (hA : ∀ᶠ n in (U : Filter ℕ), A n ⊆ Finset.Icc 1 (M n) ∧
      M n / 5 + ((M n + n) / 5 - n / 4) ≤ (A n).card)
    (hB : ∀ᶠ n in (U : Filter ℕ), B n ⊆ A n ∧ ∀ x ∈ B n, x ∈ S n)
    (hloss : Tendsto (fun n => (((A n).card : ℝ) - (B n).card) / n) U (𝓝 0))
    (hout : Tendsto (fun n => ((((Finset.Icc 1 (n / 3)).filter (· ∈ S n)) \
      (multiplesInInterval (n / 3) 5 ∪
        ((Finset.Ioc (n / 4) (n / 3)).filter fun x => 5 ∣ x + n))).card : ℝ) / n)
      U (𝓝 0)) :
    Tendsto (fun n => (((multiplesInInterval (M n) 5 ∪
      ((Finset.Ioc (n / 4) (M n)).filter fun x => 5 ∣ x + n)) \ A n).card : ℝ) / n)
      U (𝓝 0) := by
  let C (n : ℕ) := (Finset.Icc 1 (M n)).filter (· ∈ S n)
  let D (n : ℕ) := multiplesInInterval (M n) 5 ∪
    ((Finset.Ioc (n / 4) (M n)).filter fun x => 5 ∣ x + n)
  have hcard : ∀ᶠ n in (U : Filter ℕ), (D n).card ≤ (A n).card :=
    hA.mono fun n h => (ramp_model_card (M n) n).trans h.2
  have hsub : ∀ᶠ n in (U : Filter ℕ), B n ⊆ A n ∧ B n ⊆ C n := by
    filter_upwards [hA, hB] with n ha hb
    exact ⟨hb.1, fun x hx => Finset.mem_filter.mpr ⟨ha.1 (hb.1 hx), hb.2 x hx⟩⟩
  apply model_holes_limit hcard hsub hloss
  apply squeeze_zero' (Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) _ hout
  filter_upwards [hM] with n hn
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (Finset.card_le_card (ramp_restrict hn))) (Nat.cast_nonneg n)

/-- Both progression losses fit the same budget, even when the upper
margin is the smaller of the two lengths. -/
theorem ramp_hole_budget {U : Ultrafilter ℕ} {M f : ℕ → ℕ} {c : ℝ}
    (hU : (U : Filter ℕ) ≤ atTop) (h₁ : 1 / 4 < c) (h₂ : c < 1 / 3)
    (hlim : Tendsto (fun n => (M n : ℝ) / n) U (𝓝 c))
    (hf : Tendsto (fun n => (f n : ℝ) / n) U (𝓝 0)) :
    ∀ᶠ n in (U : Filter ℕ), 5000 * (f n + 10) ≤ min (M n) (n - 3 * M n) := by
  have hten := (tendsto_const_div_atTop_nhds_zero_nat (10 : ℝ)).mono_left hU
  have hb := (hf.add hten).const_mul 5000
  rw [zero_add, mul_zero] at hb
  have hr := (tendsto_const_nhds (x := (1 : ℝ))).sub (hlim.const_mul 3)
  filter_upwards [hb.eventually_lt hlim (by linarith),
    hb.eventually_lt hr (by linarith), hU (eventually_gt_atTop 0)] with n hl hu hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [← add_div, ← mul_div_assoc] at hl hu
  rw [div_lt_div_iff_of_pos_right hn'] at hl
  rw [lt_sub_iff_add_lt, ← add_div, div_lt_iff₀ hn', one_mul] at hu
  have hlo : 5000 * (f n + 10) ≤ M n := by exact_mod_cast hl.le
  have hhi : 5000 * (f n + 10) + 3 * M n ≤ n := by exact_mod_cast hu.le
  omega

end Erdos361.Reciprocal
