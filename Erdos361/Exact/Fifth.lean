module

public import Erdos361.Exact.FifthReal
public import Erdos361.Exact.FifthLocal
public import Erdos361.Exact.FifthThirteenLocal
public import Erdos361.Exact.FifthNine

/-!
# Reduction of the fifth band to prefix classification

At each endpoint it suffices to classify avoiding sets as large
as the best witness. The classifications are hypotheses here.
The tie modulo nine requires no sixth candidate in either maximum.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The two interval cases and the three modular cases, with the
additional tie allowed at the specified integer endpoint J. -/
def FifthShape (A : Finset ℕ) (N n J : ℕ) : Prop :=
  FifthSimple A N n ∨ (¬ 13 ∣ n ∧ FifthThirteenDense A N n) ∨
    (N = J ∧ FifthNineDense A N n)

/-- Classification required at the lower cutoff. -/
def FifthLowControl (N n : ℕ) : Prop :=
  ∀ A ⊆ Finset.Icc 1 N, Avoids A n → fifthLow N n ≤ A.card →
    FifthShape A N n (8 * (n / 42))

/-- Classification required at the reflected cutoff. -/
def FifthHighControl (N n : ℕ) : Prop :=
  ∀ A ⊆ Finset.Icc 1 (n - N - 1), Avoids A n → fifthHigh N n ≤ A.card →
    FifthShape A N n (8 * (n / 42) - 1)

theorem fifth_low_of_control {n N : ℕ} (hd : 420 ∣ n) (hn : 100000000 ≤ n)
    (hl : n / 6 + 1000 ≤ N) (hu : 5 * N + 1000 ≤ n) (hc : FifthLowControl N n) :
    intervalMaximumSize N n = fifthLow N n := by
  refine le_antisymm (intervalMaximumSize_le ?_) (fifth_lower hd hn hl hu).1
  intro A hA ha
  rcases le_total A.card (fifthLow N n) with h | h
  · exact h
  rcases hc A hA ha h with hs | ⟨hp, hs⟩ | ⟨hj, hs⟩
  · exact fifth_simple_upper hd hn hl hu hA ha hs
  · unfold fifthLow
    rw [ite_eq_right hp]
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (fifth_thirteen_local hd hp hn hl hu hA ha hs)))
  · exact fifth_nine_tie hd hn hj hA ha hs

theorem fifth_high_of_control {n N : ℕ} (hd : 420 ∣ n) (hn : 100000000 ≤ n)
    (hl : n / 6 + 1000 ≤ N) (hu : 5 * N + 1000 ≤ n) (hc : FifthHighControl N n) :
    intervalMaximumSize (n - N - 1) n = fifthHigh N n := by
  refine le_antisymm (intervalMaximumSize_le ?_) (fifth_lower hd hn hl hu).2
  intro A hA ha
  rcases le_total A.card (fifthHigh N n) with h | h
  · exact h
  rcases hc A hA ha h with hs | ⟨hp, hs⟩ | ⟨hj, hs⟩
  · exact fifth_simple_upper_high hd hn hl hu hA ha hs
  · unfold fifthHigh
    rw [ite_eq_right hp]
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (fifth_thirteen_local_high hd hp hn hl hu hA ha hs)))
  · exact fifth_nine_tie_high hd hn hj hA ha hs

/-- At both real cutoffs all remaining assumptions concern the shapes
of competitive sets. The two integer endpoints can differ by one. -/
theorem fifth_real_of_control {s : ℝ} (hl : 1 / 6 < s) (hu : s < 1 / 5)
    (hc : ∀ᶠ n : ℕ in atTop, 420 ∣ n →
      FifthLowControl ⌊s * n⌋₊ n ∧ FifthHighControl (n - ⌊(1 - s) * n⌋₊ - 1) n) :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n →
      maximumSizeReal s n = fifthLow ⌊s * n⌋₊ n ∧
      maximumSizeReal (1 - s) n = fifthHigh (n - ⌊(1 - s) * n⌋₊ - 1) n := by
  filter_upwards [fifth_real_room hl hu, hc] with n hm hs
  intro hd
  obtain ⟨hn, hlt, hM⟩ := hm
  obtain ⟨hl₁, hu₁⟩ := hM _ (Or.inl rfl)
  obtain ⟨hl₂, hu₂⟩ := hM _ (Or.inr rfl)
  have hhigh := fifth_high_of_control hd hn hl₂ hu₂ (hs hd).2
  rw [show n - (n - ⌊(1 - s) * n⌋₊ - 1) - 1 = ⌊(1 - s) * n⌋₊ by omega] at hhigh
  exact ⟨fifth_low_of_control hd hn hl₁ hu₁ (hs hd).1, hhigh⟩

end Erdos361.Reciprocal
