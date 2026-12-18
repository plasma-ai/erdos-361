module

public import Erdos361.UpperBound.Outer.Bands.PhysicalRows
public import Erdos361.UpperBound.Outer.Bands.ScalarRows
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Outer.Bands.CoupledRows
import Erdos361.UpperBound.Outer.Bands.ProjectionCounts
import Erdos361.UpperBound.Outer.LowBands.Physical
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The terminal donor count at the band-five join -/

@[expose] public section

open Filter Topology

namespace Erdos361

open Shared

/-- On the eventual terms where row `i` is last, its corrected mass is at most the
normalized donor prefix. A strict bound on the limiting donor prefix carries to these terms. -/
theorem band5_donorMass_eventually_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a v : ℝ} (hP : StandingProfile U S P a)
    (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) {i : ℕ} (ha : (i : ℝ) * a < 4 / 21)
    (hv : P (4 / 21 - i * a) < v) :
    ∀ᶠ n : ℕ in U, ⌊bandJoin 5 / ((leastPositive (S n) : ℝ) / n)⌋₊ = i + 1 →
      ∀ D : ℕ, correctedBandRowMass (S n) 5 n (leastPositive (S n)) ⌊bandJoin 5 * n⌋₊ D i < v := by
  let x (n : ℕ) := leastPositive (S n)
  let E (n : ℕ) := ⌊bandJoin 5 * n⌋₊
  let A (n : ℕ) := (x n : ℝ) / n
  let Y (n : ℕ) := E n - i * x n
  have hjoin : bandJoin 5 = 4 / 21 := by norm_num [bandJoin, bandBaseline]
  have hE : Tendsto (fun n : ℕ => (E n : ℝ) / n) U (𝓝 (4 / 21)) := by
    rw [← hjoin]
    exact tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (abs_floor_sub_le (by rw [hjoin]; norm_num)))
  have hA : Tendsto A U (𝓝 a) := hP.scale
  have hdiff := hE.sub (hA.const_mul (i : ℝ))
  have hn₀ := hP.le_atTop (eventually_gt_atTop 0)
  have hY : Tendsto (fun n : ℕ => (Y n : ℝ) / n) U (𝓝 (4 / 21 - i * a)) := by
    apply hdiff.congr'
    filter_upwards [hn₀, hdiff.eventually (lt_mem_nhds (sub_pos.mpr ha))] with n hn hpos
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    change (0 : ℝ) < (E n : ℝ) / n - i * ((x n : ℝ) / n) at hpos
    rw [← mul_div_assoc, ← sub_div, div_pos_iff_of_pos_right hnR] at hpos
    have hiE : i * x n ≤ E n := by exact_mod_cast (sub_pos.mp hpos).le
    simp [Y, Nat.cast_sub hiE, Nat.cast_mul, sub_div, mul_div_assoc, A]
  have hmass := profileAlongCutoffs (U : Filter ℕ) S P hP.toIsProfile Y _ hY
  filter_upwards [hn₀, hx, hmass.eventually (gt_mem_nhds hv)] with n hn hx₀ hsmall hM D
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hxS : x n ∈ S n := leastPositive_mem hx₀
  have hmin (y : ℕ) (hy : y ∈ S n) (hy₀ : 0 < y) : x n ≤ y := Nat.sInf_le ⟨hy₀, hy⟩
  have hAn : 0 < A n := by dsimp [A, x]; positivity
  have hfloor := (Nat.floor_eq_iff (show 0 ≤ bandJoin 5 / A n by rw [hjoin]; positivity)).mp hM
  rw [le_div_iff₀ hAn] at hfloor
  have hfirst : (i + 1) * x n ≤ E n := by
    apply Nat.le_floor
    push_cast
    have h := mul_le_mul_of_nonneg_right hfloor.1 hnR.le
    have hAn' : A n * n = x n := div_mul_cancel₀ _ hnR.ne'
    rw [mul_assoc, hAn'] at h
    simpa using h
  have hlast : E n < (i + 2) * x n := by
    apply (Nat.floor_lt (show 0 ≤ bandJoin 5 * n by rw [hjoin]; positivity)).mpr
    rw [div_lt_iff₀ hAn] at hfloor
    have h := mul_lt_mul_of_pos_right hfloor.2 hnR
    have hAn' : A n * n = x n := div_mul_cancel₀ _ hnR.ne'
    rw [mul_assoc, hAn'] at h
    push_cast at h ⊢
    nlinarith only [h]
  have hi₁ : x n ≤ Y n := by
    dsimp [Y]
    rw [Nat.add_mul, Nat.one_mul] at hfirst
    omega
  have hi₂ : Y n < 2 * x n := by
    have hpos : 0 < 2 * x n := Nat.mul_pos (by decide) hx₀
    have hlt : E n < i * x n + 2 * x n := by simpa only [Nat.add_mul] using hlast
    dsimp [Y]
    omega
  have hrow : bandRowMass (S n) n (x n) (E n) i ≤
      (semigroupPrefixCard (S n) (Y n) : ℝ) / n := by
    refine (bandRowMass_le_card _ _ _ _ _).trans ?_
    change ((rowResidues (S n) (x n) (Y n)).card : ℝ) / n ≤ _
    rw [rowResidues_card_eq_prefix_of_lt_twice hx₀ hxS hmin hi₁ hi₂]
  change correctedBandRowMass (S n) 5 n (x n) (E n) D i < v
  unfold correctedBandRowMass
  refine (max_le (by positivity) ((sub_le_self _ ?_).trans hrow)).trans_lt hsmall
  split_ifs <;> positivity

end Erdos361
