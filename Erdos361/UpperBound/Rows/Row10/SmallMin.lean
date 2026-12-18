module

public import Erdos361.UpperBound.Rows.Row10.ShortConductor
import Erdos361.UpperBound.Rows.Row10.SmallMinCount
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.Certificates.SmallMinimum.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The order-five row at a small limiting minimum -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row10

/-- Excluding a limiting conductor eventually excludes the exact conductor starting
just beyond the floor of the same scaled ceiling. -/
private theorem eventually_no_finiteConductor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {d : ℕ} {C : ℝ} (hl : (U : Filter ℕ) ≤ atTop) (hC : 0 ≤ C)
    (hno : ¬ HasConductor U S d C) :
    ∀ᶠ n : ℕ in U, ¬ FiniteConductor (S n) d ⌊C*n⌋₊ := by
  rcases U.em (fun n : ℕ => FiniteConductor (S n) d ⌊C*n⌋₊) with h | h
  · exfalso
    apply hno
    intro θ hθ
    filter_upwards [h, hl (eventually_gt_atTop 0)] with n hn hn0
    intro z hz hcut
    apply hn z hz
    have hle := Nat.floor_le (mul_nonneg hC (Nat.cast_nonneg (α := ℝ) n))
    exact_mod_cast hle.trans_lt ((mul_lt_mul_of_pos_right hθ (Nat.cast_pos.mpr hn0)).trans_le hcut)
  · exact h

/-- Over the upper cutoff cell, absence of the three small-order conductors gives a
strict saving at every minimum scale through `1/100`, including zero. -/
theorem smallMin_profile_saving {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a c : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n : ℕ in U, 6 ∣ n ∧ 0 < leastPositive (S n))
    (hcl : 9 / 22 ≤ c) (hch : c ≤ 17 / 36) (ha : a ≤ 1 / 100)
    (h5 : ¬ HasConductor U S 5 c) (h7 : ¬ HasConductor U S 7 (1 / 3))
    (h9 : ¬ HasConductor U S 9 (1 / 3)) : P c + 4/5775 ≤ (2*c-1/4)/5 := by
  let T (n : ℕ) := ⌊c*n⌋₊
  let D (n : ℕ) := ⌊(1/3 : ℝ)*n⌋₊
  let x (n : ℕ) := leastPositive (S n)
  have hc : 0 ≤ c := by linarith
  have hT : Tendsto (fun n => (T n : ℝ)/n) U (𝓝 c) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (Shared.abs_floor_sub_le hc))
  have hD : Tendsto (fun n => (D n : ℝ)/n) U (𝓝 (1/3 : ℝ)) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le (by norm_num)))
  have hx : Tendsto (fun n => (x n : ℝ)/n) U (𝓝 a) := hP.scale
  have hbudget := ((hT.const_mul 2).add (hx.const_mul 3)).eventually
    (gt_mem_nhds (show 2*c + 3*a < 1 by linarith))
  have h5' := eventually_no_finiteConductor hP.le_atTop hc h5
  have h7' := eventually_no_finiteConductor hP.le_atTop (by norm_num) h7
  have h9' := eventually_no_finiteConductor hP.le_atTop (by norm_num) h9
  have hlim := (hT.const_mul (3/11 : ℝ)).add (((hT.sub hD).add (hx.const_mul 2)).const_mul (1/77 : ℝ))
  have hcount := le_of_tendsto_of_tendsto (hP.tendsto c) hlim (by
    filter_upwards [hP.omits, hS, h5', h7', h9', hbudget, hP.le_atTop (eventually_gt_atTop 0)]
      with n hn hnS hn5 hn7 hn9 hbn hn0
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hbn' : 2 * (T n : ℝ)/n + 3 * (x n : ℝ)/n < 1 := by
      simpa only [Pi.add_apply, ← mul_div_assoc] using hbn
    rw [← add_div, div_lt_iff₀ hnR, one_mul] at hbn'
    have hle : D n ≤ T n := Nat.floor_mono
      (mul_le_mul_of_nonneg_right (show (1/3 : ℝ) ≤ c by linarith) hnR.le)
    have h := smallMin_finite_count (Row2.leastPositive_mem hnS.2) hnS.2 rfl hn hnS.1 hle
      (by exact_mod_cast hbn') hn5 hn7 hn9
    have h' := div_le_div_of_nonneg_right h hnR.le
    change (semigroupPrefixCard (S n) (T n) : ℝ)/n ≤ _ at h' ⊢
    convert h' using 1; ring)
  have hsave := Certificates.SmallMinimum.saving_of_mem hcl hch
  linarith

end Erdos361.Row10
