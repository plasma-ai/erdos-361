module

public import Erdos361.Exact.FinalStability
public import Erdos361.Exact.FinalSwitchCorrection
import Erdos361.Exact.FinalCompetitive
import Erdos361.Exact.FinalLocal
import Erdos361.Exact.FinalModular
import Mathlib.Tactic.Linarith

/-!
# Exact counts and the correction from the last profile classifications

The finite argument works for every avoiding set once a competitive
prefix meets the density test. The two applications of stability use
different integer endpoints.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

private theorem final_dense_cases {s : ℝ} {n N : ℕ} {C : Finset ℕ}
    (h : FinalDense s n N (10 ^ 20) C) : FinalLocalDense s n N C ∨ FinalModular s n N C := by
  simpa only [FinalDense, FinalLocalDense, FinalModular, or_assoc] using h

/-- An avoiding set either falls short of the proposed count or has
a competitive prefix to which one of the five local bounds applies. -/
theorem final_upper_of_dense {s : ℝ} {n : ℕ} (hl : 3 / 7 < s) (hu : s < 4 / 9)
    (hd : 420 ∣ n) (hn : 10 ^ 20 ≤ n)
    (hlo : ∀ A ⊆ Icc 1 ⌊s * n⌋₊, Avoids A n → FinalCompetitive s n A →
      FinalDense s n ⌊s * n⌋₊ (10 ^ 20) A)
    (hhi : let N := n - ⌊(1 - s) * n⌋₊ - 1
      ∀ C ⊆ Icc 1 N, Avoids C n → FinalCompetitive s n C → FinalDense s n N (10 ^ 20) C) :
    maximumSizeReal s n ≤ (finalSwitchCounts s n).1 ∧
      maximumSizeReal (1 - s) n ≤ (finalSwitchCounts s n).2 := by
  constructor
  · apply intervalMaximumSize_le
    intro A hA ha
    rcases le_total A.card (finalSwitchCounts s n).1 with h | h
    · exact h
    have hcomp := final_competitive_lower hl hu hd (by omega) h
    rcases final_dense_cases (hlo A hA ha hcomp) with hc | hc
    · exact final_local_lower hl hu hd hn hA ha hc
    · exact final_modular_lower hl hu hd hn hA ha hcomp hc
  · apply intervalMaximumSize_le
    intro A hA ha
    rcases le_total A.card (finalSwitchCounts s n).2 with h | h
    · exact h
    have hcomp := final_competitive_high hl hu hd (by omega) hA ha h
    let N := n - ⌊(1 - s) * n⌋₊ - 1
    have hav : Avoids (A ∩ Icc 1 N) n :=
      fun B hb => ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left))
    rcases final_dense_cases (hhi _ inter_subset_right hav hcomp) with hc | hc
    · exact final_local_high hl hu hd hn hA ha hc
    · exact final_modular_high hl hu hd hn hA ha hcomp hc

private theorem final_both_prefixes {s : ℝ} {q : ℕ} (hl : 3 / 7 < s) (hu : s < 4 / 9)
    (hc : FinalClassification s q) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, q ∣ n →
      let M := ⌊s * n⌋₊
      let N := n - ⌊(1 - s) * n⌋₊ - 1
      (∀ A ⊆ Icc 1 M, Avoids A n → FinalCompetitive s n A → FinalDense s n M K A) ∧
      (∀ C ⊆ Icc 1 N, Avoids C n → FinalCompetitive s n C → FinalDense s n N K C) := by
  have hM : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) atTop (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le le_rfl
      (Eventually.of_forall (Shared.abs_floor_sub_le (by linarith)))
  have hN : Tendsto (fun n : ℕ => ((n - ⌊(1 - s) * n⌋₊ - 1 : ℕ) : ℝ) / n) atTop (𝓝 s) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
    refine Eventually.of_forall fun n => ?_
    have h := Shared.abs_reflectedCutoff_sub_le (show 0 ≤ 1 - s by linarith) (by linarith) n
    rwa [sub_sub_cancel] at h
  filter_upwards [final_stability hc hl hu hM K, final_stability hc hl hu hN K] with n h₁ h₂
  exact fun hd => ⟨h₁ hd, h₂ hd⟩

/-- Every maximizer has few holes in one of the five specified sets.
In the reflected column only its strict prefix enters this classification. -/
def FinalMaximizers (s : ℝ) (n K : ℕ) : Prop :=
  let M := ⌊s * n⌋₊
  let H := ⌊(1 - s) * n⌋₊
  let N := n - H - 1
  (∀ A ⊆ Icc 1 M, Avoids A n → A.card = maximumSizeReal s n → FinalDense s n M K A) ∧
  (∀ A ⊆ Icc 1 H, Avoids A n → A.card = maximumSizeReal (1 - s) n →
    FinalDense s n N K (A ∩ Icc 1 N))

theorem final_maximizers_of_classification {s : ℝ} {q : ℕ} (hl : 3 / 7 < s) (hu : s < 4 / 9)
    (hc : FinalClassification s q) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, q ∣ n → FinalMaximizers s n K := by
  filter_upwards [final_both_prefixes hl hu hc K, eventually_ge_atTop 1000] with n h hn
  intro hd
  have h420 := hc.dvd.trans hd
  obtain ⟨h₁, h₂⟩ := h hd
  obtain ⟨hl₁, hl₂⟩ := final_switch_lower hl hu h420 hn
  constructor
  · intro A hA ha he
    exact h₁ A hA ha (final_competitive_lower hl hu h420 hn (hl₁.trans_eq he.symm))
  · intro A hA ha he
    apply h₂ _ inter_subset_right _ (final_competitive_high hl hu h420 hn hA ha
      (hl₂.trans_eq he.symm))
    exact fun B hb => ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left))

/-- Both columns follow from the classifications alone. No hypothesis
about finite extremizers or about the size of the error is required. -/
theorem final_exact_of_classification {s : ℝ} {q : ℕ} (hl : 3 / 7 < s) (hu : s < 4 / 9)
    (hc : FinalClassification s q) :
    ∀ᶠ n : ℕ in atTop, q ∣ n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = finalSwitchCounts s n := by
  filter_upwards [final_both_prefixes hl hu hc (10 ^ 20), eventually_ge_atTop (10 ^ 20)]
    with n h hn
  intro hd
  obtain ⟨h₁, h₂⟩ := h hd
  have h420 := hc.dvd.trans hd
  obtain ⟨hl₁, hl₂⟩ := final_switch_lower hl hu h420 (by omega)
  obtain ⟨hu₁, hu₂⟩ := final_upper_of_dense hl hu h420 hn h₁ h₂
  exact Prod.ext (le_antisymm hu₁ hl₁) (le_antisymm hu₂ hl₂)

theorem square_root_final_of_classification {s : ℝ} {q : ℕ} (hl : 3 / 7 < s) (hu : s < 4 / 9)
    (hc : FinalClassification s q) :
    SquareRootBound s (fun n => q ∣ n) ∧ SquareRootBound (1 - s) (fun n => q ∣ n) := by
  apply square_root_final_of_upper_on hl hu hc.dvd
  filter_upwards [final_exact_of_classification hl hu hc] with n he
  intro hd
  rw [← he hd]
  exact ⟨le_rfl, le_rfl⟩

end Erdos361.Reciprocal
