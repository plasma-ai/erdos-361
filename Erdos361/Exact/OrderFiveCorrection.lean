module

public import Erdos361.Exact.OrderFiveTable
public import Erdos361.Exact.SquareRootBound
import Erdos361.Exact.CentralCorrection
import Erdos361.Exact.ResidueCorrection
import Erdos361.Exact.SquareRootCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Both terms outside the multiples of thirty -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The common denominator twenty accounts for both possible divisors
and the order-five ramp. The reflected count includes the pairs above N. -/
private theorem order_five_linear {s : ℝ} (hl : 0 < s) (hu : s < 11 / 24)
    (h₄ : s ≠ 1 / 4) (h₃ : s ≠ 1 / 3) {n : ℕ} (h6 : 6 ∣ n) (hn : 72 ≤ n) :
    ∃ x : ℝ, (x = s / 4 ∨ x = s / 5 ∨ x = 2 * s / 5 - 1 / 20) ∧
      |((orderFiveCounts s n).1 : ℝ) - x * n| ≤ 10 ∧
      |((orderFiveCounts s n).2 : ℝ) - (1 / 2 - s + x) * n| ≤ 10 := by
  let M := ⌊s * n⌋₊
  let N := n - ⌊(1 - s) * n⌋₊ - 1
  let L := (orderFiveCounts s n).1
  let H := (orderFiveCounts s n).2
  have hm : |(M : ℝ) - s * n| ≤ 2 := Shared.abs_floor_sub_le hl.le n
  have hN := Shared.abs_reflectedCutoff_sub_le (show 0 ≤ 1 - s by linarith) (by linarith) n
  rw [sub_sub_cancel] at hN
  change |(N : ℝ) - s * n| ≤ 2 at hN
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp hm
  obtain ⟨hn₁, hn₂⟩ := abs_le.mp hN
  have hn' : (72 : ℝ) ≤ n := by exact_mod_cast hn
  have htop : 2 * N ≤ n := by
    exact_mod_cast (show 2 * (N : ℝ) ≤ n by
      linarith [mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg (α := ℝ) n)])
  have hcounts : ∃ r b : ℕ, ((r = 5 ∧ b = 0) ∨ (r = 4 ∧ b = 0) ∨ (r = 8 ∧ b = 1)) ∧
      r * M ≤ 20 * L + b * n + 80 ∧ 20 * L + b * n ≤ r * M + 80 ∧
      r * N + 10 * n ≤ 20 * H + b * n + 20 * N + 80 ∧
      20 * H + b * n + 20 * N ≤ r * N + 10 * n + 80 := by
    simp only [L, H, orderFiveCounts, h6, not_true_eq_false, ite_false, h₄, h₃,
      ite_eq_left (show s < 17 / 36 by linarith)]
    split
    · by_cases h4 : 4 ∣ n
      · refine ⟨4, 0, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
        simp only [ite_eq_left h4]
        unfold M N at *
        omega
      · refine ⟨5, 0, Or.inl ⟨rfl, rfl⟩, ?_⟩
        simp only [ite_eq_right h4]
        unfold M N at *
        omega
    · rename_i h
      have hlow := mul_le_mul_of_nonneg_right
        (le_of_not_gt fun h' => h (Or.inl h')) (Nat.cast_nonneg (α := ℝ) n)
      have hM : n ≤ 4 * M + 8 := by exact_mod_cast (show (n : ℝ) ≤ 4 * M + 8 by linarith)
      have hN' : n ≤ 4 * N + 8 := by exact_mod_cast (show (n : ℝ) ≤ 4 * N + 8 by linarith)
      refine ⟨8, 1, Or.inr (Or.inr ⟨rfl, rfl⟩), ?_⟩
      unfold M N at *
      unfold rampFiveMoreCount rampFiveCount
      split <;> omega
  obtain ⟨r, b, hr, h₁, h₂, h₃, h₄⟩ := hcounts
  have h₁' : r * (M : ℝ) ≤ 20 * L + (b : ℝ) * n + 80 := by exact_mod_cast h₁
  have h₂' : 20 * (L : ℝ) + (b : ℝ) * n ≤ r * (M : ℝ) + 80 := by exact_mod_cast h₂
  have h₃' : r * (N : ℝ) + 10 * n ≤ 20 * H + (b : ℝ) * n + 20 * N + 80 := by
    exact_mod_cast h₃
  have h₄' : 20 * (H : ℝ) + (b : ℝ) * n + 20 * N ≤ r * (N : ℝ) + 10 * n + 80 := by
    exact_mod_cast h₄
  let x := ((r : ℝ) * s - b) / 20
  refine ⟨x, ?_, ?_⟩
  · unfold x
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast
    · left; ring
    · right; left; ring
    · right; right; ring
  change |(L : ℝ) - x * n| ≤ 10 ∧ |(H : ℝ) - (1 / 2 - s + x) * n| ≤ 10
  rw [abs_le, abs_le]
  unfold x
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num at h₁' h₂' h₃' h₄' ⊢ <;>
    constructor <;> constructor <;> linarith only [hm₁, hm₂, hn₁, hn₂, h₁', h₂', h₃', h₄']

/-- At the quarter and third use the reciprocal results. Near one half
the central estimate includes the interval row and its correction. -/
theorem square_root_of_order_five {s : ℝ} (hl : 0 < s) (hu : s ≤ 1 / 2)
    (he : ∀ᶠ n : ℕ in atTop, ¬ 30 ∣ n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = orderFiveCounts s n) :
    SquareRootBound s (fun n => ¬ 30 ∣ n) ∧ SquareRootBound (1 - s) (fun n => ¬ 30 ∣ n) := by
  classical
  have restrict {c : ℝ} (h : SquareRootBound c (fun _ => True)) :
      SquareRootBound c (fun n => ¬ 30 ∣ n) := by
    obtain ⟨C, h⟩ := h
    exact ⟨C, h.mono fun _ h _ => h trivial⟩
  rcases le_or_gt (11 / 24) s with h | h
  · exact (square_root_central_closed h hu).imp restrict restrict
  by_cases h₄ : s = 1 / 4
  · subst s
    simpa using And.intro (restrict (square_root_reciprocal 4 (by decide)))
      (restrict (square_root_complement 4 (by decide)))
  by_cases h₃ : s = 1 / 3
  · subst s
    simpa using And.intro (restrict (square_root_reciprocal 3 (by decide)))
      (restrict (square_root_complement 3 (by decide)))
  let a := max (s / 3) (2 * s / 3 - 1 / 6)
  let b := max ((1 - s) / 3) (2 * (1 - s) / 3 - 1 / 6)
  let f := 2 * s / 5 - 1 / 20
  let S : Finset ℝ := {s / 2, a, s / 4, s / 5, f}
  let T : Finset ℝ := {(1 - s) / 2, b, 1 / 2 - s + s / 4, 1 / 2 - s + s / 5, 1 / 2 - s + f}
  have ht : 0 < 1 - s := by linarith
  have hrows : ∀ᶠ n : ℕ in atTop, ¬ 30 ∣ n →
      (∃ x ∈ S, |(maximumSizeReal s n : ℝ) - x * n| ≤ 10) ∧
      (∃ x ∈ T, |(maximumSizeReal (1 - s) n : ℝ) - x * n| ≤ 10) := by
    filter_upwards [he, residue_approx hl (by linarith), residue_approx ht (by linarith),
      eventually_ge_atTop 72] with n he hlo hhi hn
    intro h30
    by_cases h6 : 6 ∣ n
    · obtain ⟨x, hx, hx₁, hx₂⟩ := order_five_linear hl h h₄ h₃ h6 hn
      rw [← he h30] at hx₁ hx₂
      exact ⟨⟨x, by rcases hx with rfl | rfl | rfl <;> simp [S, f], hx₁⟩,
        ⟨1 / 2 - s + x, by rcases hx with rfl | rfl | rfl <;> simp [T, f], hx₂⟩⟩
    · exact ⟨⟨if ¬ 2 ∣ n then s / 2 else a, by split <;> simp [S],
        (hlo h6).trans (by norm_num)⟩,
        ⟨if ¬ 2 ∣ n then (1 - s) / 2 else b, by split <;> simp [T],
          (hhi h6).trans (by norm_num)⟩⟩
  exact ⟨square_root_of_linear hl ⟨S, 10, hrows.mono fun _ h hp => (h hp).1⟩,
    square_root_of_linear ht ⟨T, 10, hrows.mono fun _ h hp => (h hp).2⟩⟩

end Erdos361.Reciprocal
