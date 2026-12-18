module

public import Erdos361.Exact.FourExact
import Erdos361.Exact.FourZero
import Erdos361.Exact.FourSmallRight
import Erdos361.Exact.FourLargeRight
import Mathlib.Tactic.Linarith

/-!
# The quarter bound between two fifths and five twelfths

The extra factor of seven in the target preserves the quarter
bound to the right. The two positive-scale exclusions use that
factor, while the finite estimates remain unchanged.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

theorem four_control_right {s : ℝ} (hl : 2 / 5 < s) (hu : s < 5 / 12) : FourControl 210 s := by
  intro U S P a hP hS h4 ha hm
  rcases ha.eq_or_lt with he | hp
  · exact four_zero_right hP hS hl.le (by linarith) he.symm hm
  rcases lt_or_ge a (s / 3) with h | h
  · exact (four_small_right hP hS hp hl hu h hm).elim
  · exact (four_large_right hP hS h4 hl hu h hm).elim

theorem four_real_right {s : ℝ} (hl : 2 / 5 < s) (hu : s < 5 / 12) :
    ∀ᶠ n in atTop, 210 ∣ n → ¬ 4 ∣ n →
      maximumSizeReal s n = ⌊s * n⌋₊ / 4 + 2 ∧
      let N := n - ⌊(1 - s) * n⌋₊ - 1
      maximumSizeReal (1 - s) n = n / 2 - N + N / 4 :=
  four_real_of_control (by decide) (by linarith) (by linarith) (four_control_right hl hu)

end Erdos361.Reciprocal
