module

public import Erdos361.Exact.SmallDirect
public import Erdos361.Exact.OuterTableRows
import all Erdos361.Exact.MiddleCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Direct counts below one sixth and above five sixths -/

@[expose] public section

open Filter
open scoped Classical

namespace Erdos361.Reciprocal

/-- The two columns of an open band on targets divisible by every
integer through the next reciprocal denominator. -/
def OuterBandFormula : Prop :=
  ∀ {k : ℕ} {s : ℝ}, 6 ≤ k → 1 / ((k : ℝ) + 1) < s → s < 1 / (k : ℝ) →
    (∀ᶠ n : ℕ in atTop, OuterTarget k n →
      maximumSizeReal s n = outerBandLow k s ⌊s * n⌋₊ n ∧
      maximumSizeReal (1 - s) n = outerBandHigh k s (n - ⌊(1 - s) * n⌋₊ - 1) n) ∧
    SquareRootBound s (OuterTarget k) ∧ SquareRootBound (1 - s) (OuterTarget k)

/-- At a reciprocal or off the exceptional progression use the
small-cutoff counts. For all other targets take the best valid row. -/
noncomputable def outerDirectCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  if SmallTargets s n then smallCounts s n
  else (outerBandLow ⌊1 / s⌋₊ s ⌊s * n⌋₊ n,
    outerBandHigh ⌊1 / s⌋₊ s (n - ⌊(1 - s) * n⌋₊ - 1) n)

/-- The reciprocal and open-band cases give both exact counts and
a common error bound for each column over all targets. -/
theorem outer_direct_of_bands (H : OuterBandFormula) {s : ℝ} (hl : 0 < s) (hu : s < 1 / 6) :
    (∀ᶠ n : ℕ in atTop, (maximumSizeReal s n, maximumSizeReal (1 - s) n) =
      outerDirectCounts s n) ∧
    SquareRootBound s (fun _ => True) ∧ SquareRootBound (1 - s) (fun _ => True) := by
  have hsmall := small_direct hl hu
  have hroot := square_root_small_direct hl hu
  let k := ⌊1 / s⌋₊
  have hk : 6 ≤ k := Nat.le_floor (by rw [le_div_iff₀ hl]; push_cast; linarith)
  have hfloor : (k : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
  rcases hfloor.eq_or_lt with he | he
  · have hrec : s = 1 / (⌈1 / s⌉₊ : ℝ) := by
      rw [← he, Nat.ceil_natCast, he, one_div_one_div]
    have ht (n : ℕ) : SmallTargets s n := Or.inl hrec
    refine ⟨?_, ?_⟩
    · filter_upwards [hsmall] with n hn
      rw [outerDirectCounts, ite_eq_left (ht n)]
      exact hn (ht n)
    · rwa [show SmallTargets s = fun _ => True from
        funext fun n => propext (iff_true_intro (ht n))] at hroot
  have hnext : 1 / s < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hceil : ⌈1 / s⌉₊ = k + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _), Nat.succ_sub_one, Nat.cast_succ]
    exact ⟨he, hnext.le⟩
  have hkl : 1 / ((k : ℝ) + 1) < s := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hl] at hnext
    linarith
  have hku : s < 1 / (k : ℝ) := by
    rw [lt_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < k))]
    rw [lt_div_iff₀ hl] at he
    linarith
  have htarget (n : ℕ) (hn : ¬ SmallTargets s n) : OuterTarget k n := by
    have hd : outerModulus s ∣ n := by_contra fun h => hn (Or.inr h)
    rw [outerModulus, min_eq_left (by linarith : s ≤ 1 - s), hceil, Finset.lcm_dvd_iff] at hd
    exact fun i hi hj => hd i (Finset.mem_Icc.mpr ⟨hi, hj⟩)
  obtain ⟨hband, hboth⟩ := H hk hkl hku
  refine ⟨?_, middle_merge_both hroot hboth (fun n _ => or_iff_not_imp_left.mpr (htarget n))⟩
  filter_upwards [hsmall, hband] with n hs hb
  unfold outerDirectCounts
  split_ifs with hn
  · exact hs hn
  · obtain ⟨h₁, h₂⟩ := hb (htarget n hn)
    exact Prod.ext h₁ h₂

end Erdos361.Reciprocal
