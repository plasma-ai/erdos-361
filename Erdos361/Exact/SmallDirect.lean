module

public import Erdos361.Exact.ReciprocalExact
public import Erdos361.Exact.ComplementExact
public import Erdos361.Exact.OuterReal
public import Erdos361.Exact.SquareRootCases
import Mathlib.Tactic.Linarith

/-! # Reciprocal and strict outer cases below one sixth -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- In an open band the exceptional progression consists of multiples
of the least common multiple through the next integer above 1/s. -/
def SmallTargets (s : ℝ) (n : ℕ) : Prop :=
  s = 1 / (⌈1 / s⌉₊ : ℝ) ∨ ¬ outerModulus s ∣ n

noncomputable def smallCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  let k := ⌈1 / s⌉₊
  if s = 1 / (k : ℝ) then
    (davisValue k n (n / k), complementValue k n ⌊(1 - s) * n⌋₊)
  else (outerValue s n, outerValue (1 - s) n)

private theorem small_denominator {s : ℝ} (hl : 0 < s) (hu : s < 1 / 6) :
    7 ≤ ⌈1 / s⌉₊ := by
  have h : (6 : ℝ) < 1 / s := (lt_div_iff₀ hl).mpr (by linarith)
  exact_mod_cast h.trans_le (Nat.le_ceil (1 / s))

/-- Each potentially exceptional target is a multiple of 420. -/
theorem small_targets_off {s : ℝ} (hl : 0 < s) (hu : s < 1 / 6)
    {n : ℕ} (hn : ¬ 420 ∣ n) : SmallTargets s n := by
  right
  intro hd
  rw [outerModulus, min_eq_left (by linarith : s ≤ 1 - s), Finset.lcm_dvd_iff] at hd
  have hk := small_denominator hl hu
  have dvd (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ 7) : i ∣ n :=
    hd i (Finset.mem_Icc.mpr ⟨hi, hj.trans hk⟩)
  have := dvd 3 (by decide) (by decide)
  have := dvd 4 (by decide) (by decide)
  have := dvd 5 (by decide) (by decide)
  have := dvd 7 (by decide) (by decide)
  omega

theorem small_direct {s : ℝ} (hl : 0 < s) (hu : s < 1 / 6) :
    ∀ᶠ n : ℕ in atTop, SmallTargets s n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = smallCounts s n := by
  let k := ⌈1 / s⌉₊
  have hk : 7 ≤ k := small_denominator hl hu
  by_cases h : s = 1 / (k : ℝ)
  · filter_upwards [maximumSizeReal_reciprocal_exact k (by omega),
      maximumSizeReal_complement_exact k (by omega)] with n hr hc
    intro _
    rw [smallCounts, ite_eq_left h]
    change (_, _) = (davisValue k n (n / k), complementValue k n _)
    rw [h, hr, hc]
  filter_upwards [outer_real_exact hl (by linarith),
    outer_real_exact (show 0 < 1 - s by linarith) (by linarith)] with n hr hc
  intro hn
  have hd := hn.resolve_left h
  have hd' : ¬ outerModulus (1 - s) ∣ n := by
    simpa only [outerModulus, sub_sub_cancel, min_comm (1 - s) s] using hd
  rw [smallCounts, ite_eq_right h, hr hd, hc hd']

theorem square_root_small_direct {s : ℝ} (hl : 0 < s) (hu : s < 1 / 6) :
    SquareRootBound s (SmallTargets s) ∧ SquareRootBound (1 - s) (SmallTargets s) := by
  let k := ⌈1 / s⌉₊
  have hk : 7 ≤ k := small_denominator hl hu
  by_cases h : s = 1 / (k : ℝ)
  · have ht : SmallTargets s = fun _ => True := by
      funext n
      exact propext (iff_true_intro (Or.inl h))
    rw [ht, h]
    exact ⟨square_root_reciprocal k (by omega), square_root_complement k (by omega)⟩
  have ht : SmallTargets s = fun n => ¬ outerModulus s ∣ n := by
    funext n
    exact propext (or_iff_right h)
  rw [ht]
  refine ⟨square_root_outer hl (by linarith), ?_⟩
  simpa only [outerModulus, sub_sub_cancel, min_comm (1 - s) s] using
    square_root_outer (show 0 < 1 - s by linarith) (by linarith)

end Erdos361.Reciprocal
