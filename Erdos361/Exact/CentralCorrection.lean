module

public import Erdos361.Exact.SquareRootHalf
import Erdos361.Exact.CentralTable
import Erdos361.Exact.HalfCorrection
import Erdos361.Exact.ResidueCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The square-root correction throughout the central interval -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The two rounded prefixes have the same linear terms. The margin
below one half lets us use the same error bound for both. -/
private theorem central_ramps {s : ℝ} (hl : 7 / 16 < s) (hu : s ≤ 17 / 36)
    {n X : ℕ} (h6 : 6 ∣ n) (hn : 72 ≤ n) (hX : |(X : ℝ) - s * n| ≤ 2) :
    X ≤ n / 2 ∧
    |(rampFiveMoreCount X n : ℝ) - (2 * s / 5 - 1 / 20) * n| ≤ 4 ∧
    |(sevenMoreCount X n : ℝ) - (3 * s / 7 - 1 / 14) * n| ≤ 4 := by
  have hn' : (72 : ℝ) ≤ n := by exact_mod_cast hn
  have hlow := mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg (α := ℝ) n)
  have hhigh := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) n)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hX
  have h₁ : n ≤ 3 * X := by exact_mod_cast (show (n : ℝ) ≤ 3 * X by linarith)
  have h₂ : 2 * X ≤ n := by exact_mod_cast (show 2 * (X : ℝ) ≤ n by linarith)
  refine ⟨by omega, ?_, ?_⟩
  · let R := rampFiveMoreCount X n
    have hb : 8 * (X : ℝ) ≤ 20 * R + n + 40 ∧ 20 * (R : ℝ) + n ≤ 8 * X + 40 := by
      exact_mod_cast (show 8 * X ≤ 20 * R + n + 40 ∧ 20 * R + n ≤ 8 * X + 40 by
        unfold R rampFiveMoreCount rampFiveCount
        split <;> omega)
    exact abs_le.mpr ⟨by linarith only [hlo, hb.1], by linarith only [hhi, hb.2]⟩
  · let R := sevenMoreCount X n
    have hb : 6 * (X : ℝ) ≤ 14 * R + n + 42 ∧ 14 * (R : ℝ) + n ≤ 6 * X := by
      exact_mod_cast (show 6 * X ≤ 14 * R + n + 42 ∧ 14 * R + n ≤ 6 * X by
        unfold R sevenMoreCount
        omega)
    exact abs_le.mpr ⟨by linarith only [hlo, hb.1], by linarith only [hhi, hb.2]⟩

private theorem central_six {s : ℝ} (hl : 7 / 16 < s) {n : ℕ} (h6 : 6 ∣ n) :
    let M := ⌊s * n⌋₊
    let N := n - ⌊(1 - s) * n⌋₊ - 1
    centralCounts s n = (rampFiveMoreCount M n + 1, n / 2 - N + rampFiveMoreCount N n) ∨
    centralCounts s n = (sevenMoreCount M n + 2, n / 2 - N + sevenMoreCount N n + 1) ∨
    centralCounts s n =
      (M - n / 3 + 1 + triangularInverse (n - 2 * M), n / 6 + 1) := by
  by_cases h30 : 30 ∣ n
  · simp only [centralCounts, h30, not_true_eq_false, ite_false]
    split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · simp only [centralCounts, ite_eq_left h30, orderFiveCounts, h6, not_true_eq_false,
      show ¬ s < 1 / 4 by linarith, show ¬ s < 1 / 3 by linarith,
      show s ≠ 1 / 4 by linarith, show s ≠ 1 / 3 by linarith, and_false, or_false, ite_false]
    split
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)

/-- On the lower side only the interval can contribute a growing
correction. The reflected column has finitely many linear terms. -/
private theorem square_root_of_central {s : ℝ} (hl : 7 / 16 < s) (hu : s ≤ 1 / 2)
    (he : ∀ᶠ n : ℕ in atTop,
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = centralCounts s n) :
    SquareRootBound s (fun _ => True) ∧ SquareRootBound (1 - s) (fun _ => True) := by
  classical
  rcases lt_or_ge (17 / 36) s with h | h
  · exact ⟨square_root_half h (by linarith), square_root_half (by linarith) (by linarith)⟩
  let f := 2 * s / 5 - 1 / 20
  let g := 3 * s / 7 - 1 / 14
  let a := max (s / 3) (2 * s / 3 - 1 / 6)
  let b := max ((1 - s) / 3) (2 * (1 - s) / 3 - 1 / 6)
  let S : Finset ℝ := {s / 2, a, f, g}
  let T : Finset ℝ := {(1 - s) / 2, b, 1 / 2 - s + f, 1 / 2 - s + g, 1 / 6}
  have hs : 0 < s := by linarith
  have ht : 0 < 1 - s := by linarith
  have hrows : ∀ᶠ n : ℕ in atTop,
      ((∃ x ∈ S, |(maximumSizeReal s n : ℝ) - x * n| ≤ 10) ∨
        (s < 1 / 2 ∧ |(maximumSizeReal s n : ℝ) -
          (intervalSlope s * n + intervalRoot s n)| ≤ 10)) ∧
      (∃ x ∈ T, |(maximumSizeReal (1 - s) n : ℝ) - x * n| ≤ 10) := by
    filter_upwards [he, residue_approx hs (by linarith), residue_approx ht (by linarith),
      half_count_approx (by linarith : 1 / 3 < s), eventually_ge_atTop 72]
      with n he hlo hhi hhalf hn
    by_cases h6 : 6 ∣ n
    swap
    · exact ⟨Or.inl ⟨if ¬ 2 ∣ n then s / 2 else a, by split <;> simp [S],
        (hlo h6).trans (by norm_num)⟩,
        ⟨if ¬ 2 ∣ n then (1 - s) / 2 else b, by split <;> simp [T],
          (hhi h6).trans (by norm_num)⟩⟩
    have hN := Shared.abs_reflectedCutoff_sub_le ht.le (by linarith) n
    rw [sub_sub_cancel] at hN
    obtain ⟨hm, hf, hg⟩ := central_ramps hl h h6 hn (Shared.abs_floor_sub_le hs.le n)
    obtain ⟨hn', hf', hg'⟩ := central_ramps hl h h6 hn hN
    obtain ⟨hlow, hhigh⟩ := abs_le.mp hN
    have h2 : 2 * ((n / 2 : ℕ) : ℝ) = n := by
      exact_mod_cast (show 2 * (n / 2) = n by omega)
    rcases central_six hl h6 with hrow | hrow | hrow <;>
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (he.trans hrow) <;> rw [h₁, h₂]
    · refine ⟨Or.inl ⟨f, by simp [S], ?_⟩, ⟨1 / 2 - s + f, by simp [T], ?_⟩⟩
      · rw [Nat.cast_add, Nat.cast_one]
        unfold f
        exact abs_le.mpr ⟨by linarith only [(abs_le.mp hf).1],
          by linarith only [(abs_le.mp hf).2]⟩
      · rw [Nat.cast_add, Nat.cast_sub hn']
        unfold f
        exact abs_le.mpr ⟨by linarith only [h2, hhigh, (abs_le.mp hf').1],
          by linarith only [h2, hlow, (abs_le.mp hf').2]⟩
    · refine ⟨Or.inl ⟨g, by simp [S], ?_⟩, ⟨1 / 2 - s + g, by simp [T], ?_⟩⟩
      · rw [Nat.cast_add, Nat.cast_ofNat]
        unfold g
        exact abs_le.mpr ⟨by linarith only [(abs_le.mp hg).1],
          by linarith only [(abs_le.mp hg).2]⟩
      · rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hn', Nat.cast_one]
        unfold g
        exact abs_le.mpr ⟨by linarith only [h2, hhigh, (abs_le.mp hg').1],
          by linarith only [h2, hlow, (abs_le.mp hg').2]⟩
    · refine ⟨Or.inr ⟨by linarith, ?_⟩, ⟨1 / 6, by simp [T], ?_⟩⟩
      · have hk : ⌊1 / s⌋₊ = 2 := by
          rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ hs, div_lt_iff₀ hs]
          norm_num
          constructor <;> linarith
        have hi := hhalf h6
        rw [min_eq_left hm, min_eq_left hu] at hi
        rw [intervalSlope, intervalRoot, hk, Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num]
        exact hi
      · have hdiv : 6 * ((n / 6 : ℕ) : ℝ) = n := by
          exact_mod_cast (show 6 * (n / 6) = n by omega)
        rw [Nat.cast_add, Nat.cast_one]
        exact abs_le.mpr ⟨by linarith only [hdiv], by linarith only [hdiv]⟩
  constructor
  · apply square_root_of_rows hs S 10
    exact hrows.mono fun _ h _ => h.1
  · apply square_root_of_linear ht
    exact ⟨T, 10, hrows.mono fun _ h _ => h.2⟩

/-- The closed central interval and its reflection on all target classes. -/
theorem square_root_central_closed {s : ℝ} (hl : 11 / 24 ≤ s) (hu : s ≤ 1 / 2) :
    SquareRootBound s (fun _ => True) ∧ SquareRootBound (1 - s) (fun _ => True) :=
  square_root_of_central (by linarith) hu (central_closed hl hu)

/-- One positive width extends both ends of the central interval.
The error bound and threshold may depend on the cutoff. -/
theorem square_root_central :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 11 / 24 - δ < s → s ≤ 1 / 2 →
      SquareRootBound s (fun _ => True) ∧ SquareRootBound (1 - s) (fun _ => True) := by
  obtain ⟨δ, hδ, he⟩ := central_exact
  refine ⟨min δ (1 / 48), lt_min hδ (by norm_num), ?_⟩
  intro s hl hu
  have hs : 7 / 16 < s := by linarith [min_le_right δ (1 / 48)]
  exact square_root_of_central hs hu (he s (by linarith [min_le_left δ (1 / 48)]) hu)

end Erdos361.Reciprocal
