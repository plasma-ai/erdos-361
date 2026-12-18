module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Certificates.Row6Short.Cover
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row6.PairCap
import Erdos361.UpperBound.Rows.Row6.ShortPrefix
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Row 6 at the short scales

For a least scale `0 < a ≤ 1/200`, the multiple `K x_n` of the least member with
`K = ⌈1/(200a)⌉` is an actual period of scale `Y = K a ∈ [1/200, 1/100]`, and so is each of
its multiples. The short pair cap at the periods `p Y`, the Lev prefix and the site bound are
the rows of the short-period cells, which bound `P(37/84)` by `3/28`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row6

/-- A positive multiple of an actual period is an actual period. -/
theorem isActualPeriod_mul {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {y : ℕ → ℕ}
    {Y : ℝ} (hy : IsActualPeriod U S y Y) {m : ℕ} (hm : 0 < m) :
    IsActualPeriod U S (fun n => m * y n) (m * Y) := by
  refine ⟨hy.mem.mono fun n hn => ?_, ?_, mul_pos (by exact_mod_cast hm) hy.pos⟩
  · simpa using (S n).nsmul_mem hn m
  · refine (hy.tendsto.const_mul (m : ℝ)).congr fun n => ?_
    push_cast
    ring

/-- **Row 6 at the short scales.** On multiples of `4620`, a least scale `0 < a ≤ 1/200` gives
`P(37/84) ≤ 3/28`. -/
theorem profile_le_short {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha : 0 < a)
    (ha' : a ≤ 1 / 200) : P (37 / 84) ≤ 3 / 28 := by
  by_contra! hexcess
  -- The period `K x_n` has scale `K a ∈ [1/200, 1/100]`.
  set K := ⌈1 / (200 * a)⌉₊ with hK
  have hK₁ : 1 / (200 * a) ≤ K := Nat.le_ceil _
  have hK₂ : (K : ℝ) < 1 / (200 * a) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hKpos : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hunit : 1 / (200 * a) * a = 1 / 200 := by field_simp
  have hY₀ : 1 / 200 ≤ K * a := by nlinarith [mul_le_mul_of_nonneg_right hK₁ ha.le]
  have hY₁ : K * a ≤ 1 / 100 := by nlinarith [mul_lt_mul_of_pos_right hK₂ ha]
  have hx := leastPositive_actualPeriod hP ha
  apply hexcess.not_ge
  refine Certificates.Row6Short.profile_le_of_shortRows hY₀ hY₁
    ⟨fun t => Shared.profile_nonneg hP.toIsProfile t,
      fun t ht => Shared.profile_of_nonpos hP.toIsProfile ht,
      fun t ht => shortPrefix_le hP hclass hexcess ht, fun t => ?_,
      fun p u v hp hp₁ hu hv huv => ?_⟩
  · rcases le_total t 0 with ht | ht
    · rw [Shared.profile_of_nonpos hP.toIsProfile ht]
      exact le_max_left _ _
    · exact (Shared.profile_le_self hP.toIsProfile ht).trans (le_max_right _ _)
  · -- The pair cap at the period `p K x_n`.
    have hper := isActualPeriod_mul hx (m := p * K) (Nat.mul_pos hp hKpos)
    rw [show ((p * K : ℕ) : ℝ) * a = p * (K * a) by push_cast; ring] at hper
    have h := shortPairCap hP hclass hexcess ha hper hp₁ hu hv huv
    simpa only [windowMass] using h

end Erdos361.Row6
