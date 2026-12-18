module

public import Erdos361.Exact.FinalExact
import Erdos361.Exact.FinalScale
import Erdos361.Exact.FinalMid
import Erdos361.Exact.FinalParity
import Erdos361.Exact.FinalLeft
import Erdos361.Exact.FinalDonorRight
import Mathlib.Tactic.Linarith

/-!
# Both counts on multiples of 4620

At 37/84 the four possible limiting shapes come from disjoint
ranges of the least positive element. The classification at this
single point suffices on both sides of the switch.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- Equality at the second switch leaves just the order-seven band,
the order-nine band, the terminal interval or the order-thirteen label. -/
theorem final_thirteen_classification {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 4620 ∣ n)
    (hm : P (37 / 84) = 3 / 28) : FinalThirteenCases U S P := by
  rcases le_or_gt a (1 / 24) with h | h
  · exact final_thirteen_outer hP hd hm (Or.inl h)
  rcases le_or_gt a (783 / 10000) with h₁ | h₁
  · exact (final_mid hP hd hm (Or.inl ⟨h.le, h₁⟩)).elim
  rcases le_or_gt a (4 / 49) with h₂ | h₂
  · exact (final_parity hP hd h₁.le h₂ hm).elim
  rcases le_or_gt a (4633 / 50000) with h₃ | h₃
  · exact (final_mid hP hd hm (Or.inr ⟨h₂.le, h₃⟩)).elim
  rcases le_or_gt a (2 / 21) with h₄ | h₄
  · exact (final_left hP hd h₃.le h₄ hm).elim
  rcases le_or_gt a (16 / 147) with h₅ | h₅
  · have hcap := final_leastWindowPairCap hP hd hm (by linarith)
    exact Or.inr (Or.inl (final_donor_right hP hd hm h₄ h₅ hcap).2)
  exact final_thirteen_outer hP hd hm (Or.inr h₅.le)

private theorem final_classification_4620 (s : ℝ) : FinalClassification s 4620 where
  dvd := by decide
  eleven := by
    intro U S P a _ hd
    obtain ⟨n, hn, h⟩ := hd.exists
    exact (h ((by decide : 11 ∣ 4620).trans hn)).elim
  thirteen := by
    intro U S P a hP hd
    exact final_thirteen_classification hP hd
  ramp := by
    intro U S P a _ hd
    obtain ⟨n, hn, h⟩ := hd.exists
    exact (h ((by decide : 11 ∣ 4620).trans hn)).elim

/-- The density alternatives apply to all competitive prefixes, for every tolerance. -/
theorem final_stability_4620 {s : ℝ} {N : ℕ → ℕ} (hl : 3 / 7 < s) (hu : s < 4 / 9)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s)) (K : ℕ) :
    ∀ᶠ n in atTop, 4620 ∣ n → ∀ A ⊆ Finset.Icc 1 (N n), Avoids A n →
      FinalCompetitive s n A → FinalDense s n (N n) K A :=
  final_stability (final_classification_4620 s) hl hu hN K

theorem final_maximizers_4620 {s : ℝ} (hl : 3 / 7 < s) (hu : s < 4 / 9) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, 4620 ∣ n → FinalMaximizers s n K :=
  final_maximizers_of_classification hl hu (final_classification_4620 s) K

/-- The two integer cutoffs have different winners at 37/84. -/
theorem final_exact_4620 {s : ℝ} (hl : 3 / 7 < s) (hu : s < 4 / 9) :
    ∀ᶠ n : ℕ in atTop, 4620 ∣ n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = finalSwitchCounts s n :=
  final_exact_of_classification hl hu (final_classification_4620 s)

theorem square_root_final_4620 {s : ℝ} (hl : 3 / 7 < s) (hu : s < 4 / 9) :
    SquareRootBound s (fun n => 4620 ∣ n) ∧ SquareRootBound (1 - s) (fun n => 4620 ∣ n) :=
  square_root_final_of_classification hl hu (final_classification_4620 s)

end Erdos361.Reciprocal
