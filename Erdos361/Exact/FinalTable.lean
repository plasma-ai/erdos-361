module

public import Erdos361.Exact.FinalReduction
import Erdos361.Exact.FinalSignedUnit
import Erdos361.Exact.FinalSignedThree
import Erdos361.Exact.FinalSignedParameter
import Erdos361.Exact.FinalSignedFour
import Mathlib.Tactic.NormNum

/-!
# Exact counts at both last switches on multiples of 420

For the order-eleven classification, all four remaining short prefixes
force strict inequalities. The order-thirteen classification uses the
same endpoint for the two different floor conventions.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

/-- The four families of signed certificates exclude every remaining
equality in the packing region. -/
theorem final_packing_exclusion {s : ℝ} (hs : 61 / 140 ≤ s) (hu : s < 4 / 9) :
    FinalPackingExclusion s := by
  intro U S P a hP hd hr _ hc he
  have h420 := hd.mono fun _ h => h.1
  obtain ⟨ha, hsli, hb, ht⟩ := hr
  obtain ⟨_, hR, hf, hp, D, htype, hstrict, _⟩ := hc
  rcases htype with ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk, hn, h₁, h₂⟩
  · exact final_signed_unit hP h420 hs hu ha hb ht.le hsli.le D hd hk hp hf hR hstrict he
  · exact final_signed_three hP h420 hs hu ha hb hsli ht hR D hd hk hp hf he
  · exact final_signed_parameter hP h420 hs hu ha hsli hb ht D hd hk hp hf
      hstrict hR he
  · exact final_signed_four hP h420 hs hu ha hsli hb ht D hd hk hn h₁ h₂ hp hf he

/-- Equality at both switches and along the affine part of order eleven. -/
theorem final_classification {s : ℝ} (hu : s < 4 / 9) : FinalClassification s 420 :=
  final_classification_of_packing hu
    (final_packing_exclusion (le_max_right _ _) (max_lt hu (by norm_num)))

/-- Stability of all competitive avoiding prefixes, including moving cutoffs. -/
theorem final_stability_420 {s : ℝ} {N : ℕ → ℕ} (hl : 3 / 7 < s) (hu : s < 4 / 9)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s)) (K : ℕ) :
    ∀ᶠ n in atTop, 420 ∣ n → ∀ A ⊆ Icc 1 (N n), Avoids A n →
      FinalCompetitive s n A → FinalDense s n (N n) K A :=
  final_stability (final_classification hu) hl hu hN K

/-- Every maximizer has one of the five density patterns in its prefix. -/
theorem final_maximizers_420 {s : ℝ} (hl : 3 / 7 < s) (hu : s < 4 / 9) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n → FinalMaximizers s n K :=
  final_maximizers_of_classification hl hu (final_classification hu) K

/-- Both floor conventions for every fixed cutoff between three sevenths and four ninths. -/
theorem final_exact_420 {s : ℝ} (hl : 3 / 7 < s) (hu : s < 4 / 9) :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = finalSwitchCounts s n :=
  final_exact_of_classification hl hu (final_classification hu)

theorem square_root_final_420 {s : ℝ} (hl : 3 / 7 < s) (hu : s < 4 / 9) :
    SquareRootBound s (fun n => 420 ∣ n) ∧ SquareRootBound (1 - s) (fun n => 420 ∣ n) :=
  square_root_final_of_classification hl hu (final_classification hu)

end Erdos361.Reciprocal
