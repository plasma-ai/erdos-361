module

public import Erdos361.Exact.FinalThirteen
public import Erdos361.Exact.FinalEleven
public import Erdos361.Exact.FinalPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# One packing exclusion suffices for both counts on multiples of 420

For cutoffs below the first switch the only equality classification
needed on the order-eleven side is at the switch itself.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The remaining strict comparison. The four cases include the
prefix mass floor and the additional restrictions from the packing proof. -/
def FinalPackingExclusion (t : ℝ) : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ ¬ 11 ∣ n) →
    FinalPackingRange t a → WindowPairCap P a → FinalPackingCases U S P t a →
    P t ≠ (5 * t - 1) / 11

private theorem final_eleven_of_packing {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} (ht : 61 / 140 ≤ t) (hu : t < 4 / 9)
    (h : FinalPackingExclusion t) (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in U, 420 ∣ n ∧ ¬ 11 ∣ n) (he : P t = (5 * t - 1) / 11) :
    (∃ μ lam : ZMod 11 → ℝ, LabelProfile U S t 11 μ lam ∧ μ 0 = t) ∨
      (t = 61 / 140 ∧ a = 1 / 8 ∧ P (1 / 7) - P (1 / 8) = 1 / 56) := by
  have hd' := hd.mono fun _ hn => hn.1
  rcases final_eleven_alternatives hP hd' ht hu he with hl | hb | ⟨hr, hc⟩
  · exact Or.inl hl
  · exact Or.inr hb
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hr
  have hp := final_packing_cases hP hd' hc ht hu h₁ h₂ h₃ h₄ he
  exact (h hP hd ⟨h₁, h₂, h₃, h₄⟩ hc hp he).elim

theorem final_classification_of_packing {s : ℝ} (hu : s < 4 / 9)
    (h : FinalPackingExclusion (max s (61 / 140))) : FinalClassification s 420 where
  dvd := dvd_rfl
  eleven := by
    intro U S P a hP hd hs he
    rw [max_eq_right hs] at h
    rcases final_eleven_of_packing le_rfl (by norm_num) h hP hd (by linarith) with hl | hb
    · exact Or.inr hl
    · exact Or.inl hb.2.2
  thirteen := by
    intro U S P a hP hd
    exact final_thirteen_classification hP hd
  ramp := by
    intro U S P a hP hd hs he hband
    rw [max_eq_left hs.le] at h
    exact (final_eleven_of_packing hs.le hu h hP hd he).resolve_right fun hb => hband hb.2.2

/-- Both cutoffs use the same packing comparison, even at a tie. -/
theorem final_exact_of_packing {s : ℝ} (hl : 3 / 7 < s) (hu : s < 4 / 9)
    (h : FinalPackingExclusion (max s (61 / 140))) :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = finalSwitchCounts s n :=
  final_exact_of_classification hl hu (final_classification_of_packing hu h)

theorem square_root_final_of_packing {s : ℝ} (hl : 3 / 7 < s) (hu : s < 4 / 9)
    (h : FinalPackingExclusion (max s (61 / 140))) :
    SquareRootBound s (fun n => 420 ∣ n) ∧ SquareRootBound (1 - s) (fun n => 420 ∣ n) :=
  square_root_final_of_classification hl hu (final_classification_of_packing hu h)

end Erdos361.Reciprocal
