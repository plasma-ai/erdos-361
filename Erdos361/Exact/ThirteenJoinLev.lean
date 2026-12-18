module

public import Erdos361.Exact.ThirteenJoinData
import Erdos361.UpperBound.Rows.T5b.Lev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict short-prefix scores at eleven thirty-sixths

Three linear lower bounds cover all four five-window regions.
The width of the remaining prefix permits only k d ≤ 7. In each
case a single admissible Lev interval contains the target in its
interior. For k = 7 the arity changes from fourteen to fifteen.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.LevBranches

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

set_option maxHeartbeats 1200000 in
private theorem short_lev (D : ThirteenJoinData U S P a)
    (ha : 1 / 25 ≤ a) (hb : a ≤ 2 / 45)
    (hp₁ : 1 / 18 - 29 * a / 25 ≤ P (11 / 36 - 5 * a))
    (hp₂ : 28 / 625 - 9 * a / 10 ≤ P (11 / 36 - 5 * a))
    (hp₃ : 143 * a / 1000 ≤ P (11 / 36 - 5 * a)) : False := by
  let v := 11 / 36 - 5 * a
  have hp : 0 < P v := by linarith
  obtain ⟨b, d, k, hd, hk, ht, hlo, hhi, hfill⟩ :=
    T5b.donorLev D.hP D.hD (by dsimp [v]; linarith) hp
  have hkd : k * d ≤ 7 := by
    by_contra! h
    have h₈ : (8 : ℝ) ≤ (k : ℝ) * d := by exact_mod_cast h
    have hmul := mul_le_mul_of_nonneg_right h₈ hp.le
    dsimp [v] at ht hmul hlo
    linarith
  have hd₇ := (Nat.le_mul_of_pos_left d hk).trans hkd
  have hk₇ := (Nat.le_mul_of_pos_right k hd).trans hkd
  have hf (j : ℕ) (hj : 2 * k ≤ j) (hD : d ∣ 4620) (hdj : d ∣ j) :=
    hfill j hj hD (Or.inr hdj)
  dsimp [v] at ht hlo hhi hf
  interval_cases d <;> interval_cases k <;> try omega
  · have hf' := hf 21 (by decide) (by decide) (by decide)
    norm_num [levL, levU] at hlo hhi hf'
    rcases hf' with h' | h' <;> linarith
  · have hf' := hf 19 (by decide) (by decide) (by decide)
    norm_num [levL, levU] at hlo hhi hf'
    rcases hf' with h' | h' <;> linarith
  · have hf' := hf 17 (by decide) (by decide) (by decide)
    norm_num [levL, levU] at hlo hhi hf'
    rcases hf' with h' | h' <;> linarith
  · have hf' := hf 16 (by decide) (by decide) (by decide)
    norm_num [levL, levU] at hlo hhi hf'
    rcases hf' with h' | h' <;> linarith
  · have hf' := hf 16 (by decide) (by decide) (by decide)
    norm_num [levL, levU] at hlo hhi hf'
    rcases hf' with h' | h' <;> linarith
  · have hf' := hf 15 (by decide) (by decide) (by decide)
    norm_num [levL, levU] at hlo hhi hf'
    rcases hf' with h' | h' <;> linarith
  · rcases le_total a (413 / 10000) with h | h
    · have hf' := hf 14 (by decide) (by decide) (by decide)
      norm_num [levL, levU] at hlo hhi hf'
      rcases hf' with h' | h' <;> linarith
    · have hf' := hf 15 (by decide) (by decide) (by decide)
      norm_num [levL, levU] at hlo hhi hf'
      rcases hf' with h' | h' <;> linarith
  · have hf' := hf 20 (by decide) (by decide) (by decide)
    norm_num [levL, levU] at hlo hhi hf'
    rcases hf' with h' | h' <;> linarith
  · have hf' := hf 16 (by decide) (by decide) (by decide)
    norm_num [levL, levU] at hlo hhi hf'
    rcases hf' with h' | h' <;> linarith
  · have hf' := hf 14 (by decide) (by decide) (by decide)
    norm_num [levL, levU] at hlo hhi hf'
    rcases hf' with h' | h' <;> linarith
  · have hf' := hf 18 (by decide) (by decide) (by decide)
    norm_num [levL, levU] at hlo hhi hf'
    rcases hf' with h' | h' <;> linarith
  · have hf' := hf 15 (by decide) (by decide) (by decide)
    norm_num [levL, levU] at hlo hhi hf'
    rcases hf' with h' | h' <;> linarith
  · have hf' := hf 16 (by decide) (by decide) (by decide)
    norm_num [levL, levU] at hlo hhi hf'
    rcases hf' with h' | h' <;> linarith
  · have hf' := hf 15 (by decide) (by decide) (by decide)
    norm_num [levL, levU] at hlo hhi hf'
    rcases hf' with h' | h' <;> linarith
  · have hf' := hf 18 (by decide) (by decide) (by decide)
    norm_num [levL, levU] at hlo hhi hf'
    rcases hf' with h' | h' <;> linarith
  · have hf' := hf 14 (by decide) (by decide) (by decide)
    norm_num [levL, levU] at hlo hhi hf'
    rcases hf' with h' | h' <;> linarith

theorem thirteen_join_short_lev1 (D : ThirteenJoinData U S P a)
    (ha : 1 / 25 ≤ a) (hb : a ≤ 43 / 1050) :
    P (11 / 36 - 5 * a) < 1 / 18 - 29 * a / 25 := by
  by_contra! h
  exact short_lev D (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

theorem thirteen_join_short_lev2 (D : ThirteenJoinData U S P a)
    (ha : 43 / 1050 ≤ a) (hb : a ≤ 21 / 500) :
    P (11 / 36 - 5 * a) < 1 / 18 - 23 * a / 20 := by
  by_contra! h
  exact short_lev D (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

theorem thirteen_join_short_lev3 (D : ThirteenJoinData U S P a)
    (ha : 21 / 500 ≤ a) (hb : a ≤ 43 / 1000) :
    P (11 / 36 - 5 * a) < 1 / 18 - 287 * a / 250 := by
  by_contra! h
  exact short_lev D (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

theorem thirteen_join_short_lev4 (D : ThirteenJoinData U S P a)
    (ha : 43 / 1000 ≤ a) (hb : a ≤ 2 / 45) :
    P (11 / 36 - 5 * a) < 73 * a / 500 := by
  by_contra! h
  exact short_lev D (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

end Erdos361.Reciprocal
