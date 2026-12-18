module

public import Erdos361.Exact.OuterProfileData
public import Erdos361.Certificates.BandsCoupled.Checker
public import Erdos361.UpperBound.Outer.Bands.PhysicalRows
import Erdos361.UpperBound.Outer.Bands.Sampling
import Erdos361.UpperBound.Outer.Bands.ScalarGeometry
import Erdos361.UpperBound.Outer.LowBands.Physical
import Mathlib.Tactic.Linarith

/-! # Corrected row mass at the clipped cutoff -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.BandsCoupled (ownBound)

/-- First choose the correction cutoff so the fixed error fits in the gap.
The error proportional to this cutoff then vanishes along the profile. -/
theorem outer_coupled_limit {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {k : ℕ} (D : OuterProfileData U S P a s k)
    {B : ℝ} (hB : B < bandBaseline k) :
    ∃ d : ℕ, 2 * 1000 * ownBound ≤ d ∧ ∀ᶠ n : ℕ in U,
      B < ∑ i ∈ Finset.range ⌊bandJoin k / ((leastPositive (S n) : ℝ) / n)⌋₊,
        correctedBandRowMass (S n) k n (leastPositive (S n)) ⌊min s (bandJoin k) * n⌋₊ d i := by
  have hclip : bandBaseline k ≤ P (min s (bandJoin k)) := by
    rcases le_total s (bandJoin k) with h | h
    · rw [min_eq_left h]
      exact (le_max_left _ _).trans D.hm
    rw [min_eq_right h]
    exact D.hj
  obtain ⟨d, hd, hgap⟩ := ((eventually_ge_atTop (2 * 1000 * ownBound)).and
    ((tendsto_const_div_atTop_nhds_zero_nat (bandJoin k)).eventually
      (gt_mem_nhds (sub_pos.mpr hB)))).exists
  refine ⟨d, hd, ?_⟩
  have hrem := (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)).mono_left D.hP.le_atTop
  have hmass := (hrem.const_add (B + bandJoin k / d)).eventually_lt
    (D.hP.tendsto (min s (bandJoin k))) (by linarith only [hgap, hclip])
  filter_upwards [D.hx, D.hP.le_atTop (eventually_gt_atTop 0), hmass] with n hx hn hlt
  let x := leastPositive (S n)
  let E := ⌊min s (bandJoin k) * n⌋₊
  have hE : E ≤ ⌊bandJoin k * n⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n))
  have hmin (y : ℕ) (hy : y ∈ S n) (hy₀ : 0 < y) : x ≤ y := Nat.sInf_le ⟨hy₀, hy⟩
  have hsum := sum_bandRowMass_le_corrected (S := S n) (k := k) (E := E) (D := d) hn hx
  dsimp only at hsum
  rw [sum_bandRowMass_eq hn hx (leastPositive_mem hx) hmin hE] at hsum
  exact lt_of_add_lt_add_right (lt_of_add_lt_add_right (hlt.trans_le hsum))

end Erdos361.Reciprocal
