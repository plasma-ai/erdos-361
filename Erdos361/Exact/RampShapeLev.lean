module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Exact.RampShapeLevFinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Limiting equality on the prime-five ramp

Between one quarter and one third, a set attaining the linear bound
has full limiting span and triple growth after adjoining zero.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

/-- The density of the prime-five construction forces equality in
the first four Lev increments, also after discarding o(n) members. -/
theorem ramp_lev {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {C : ℕ → Finset ℕ} {c p : ℝ}
    (hU : (U : Filter ℕ) ≤ atTop) (hc : 1 / 4 < c) (hc' : c < 1 / 3)
    (hp : (2 * c - 1 / 4) / 5 ≤ p)
    (hC : Tendsto (fun n => ((C n).card : ℝ) / n) U (𝓝 p))
    (hgood : ∀ᶠ n in U, 12 ∣ n ∧ n ∉ S n ∧
      C n ⊆ Finset.Icc 1 ⌊c * n⌋₊ ∧ (∀ x ∈ C n, x ∈ S n)) :
    p = (2 * c - 1 / 4) / 5 ∧ (∀ᶠ n in U, (C n).gcd id = 1) ∧
    Tendsto (fun n => (((C n).sup id : ℕ) : ℝ) / n) U (𝓝 c) ∧
    Tendsto (fun n => (((insert 0 (C n)) + (insert 0 (C n))).card : ℝ) / n)
      U (𝓝 (3 * p)) := by
  let m (n : ℕ) := ((C n).card : ℝ) / n
  let X (n : ℕ) := (((C n).sup id : ℕ) : ℝ) / n
  let b (n : ℕ) := ((insert 0 (C n) + insert 0 (C n)).card : ℝ) / n
  have hone : Tendsto (fun n : ℕ => 1 / (n : ℝ)) U (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hU
  have hb : ∀ᶠ n in (U : Filter ℕ), (C n).gcd id = 1 ∧ X n ≤ c ∧
      3 * m n ≤ b n + 1 / n ∧ 2 * b n + 14 * m n + 1 ≤ 8 * X n + 15 * (1 / n) := by
    filter_upwards [hgood, hU (eventually_gt_atTop 0),
      ((hC.sub hone).const_mul 5).eventually (lt_mem_nhds (by linarith : c < 5 * (p - 0))),
      (hC.const_mul 20).eventually (lt_mem_nhds (by linarith : 1 < 20 * p))]
        with n hg hn hd hcov
    obtain ⟨hdvd, hmiss, hsub, hmem⟩ := hg
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hfloor := Nat.floor_le (show 0 ≤ c * n from mul_nonneg (by linarith) hn'.le)
    rw [← sub_div, ← mul_div_assoc, lt_div_iff₀ hn'] at hd
    rw [← mul_div_assoc, lt_div_iff₀ hn', one_mul] at hcov
    have hsize : 2 ≤ (C n).card := by
      have h : 1 < ((C n).card : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) ⌊c * n⌋₊]
      exact_mod_cast h
    have hdense : ⌊c * n⌋₊ ≤ 5 * ((C n).card - 1) := by
      apply (Nat.cast_le (α := ℝ)).mp
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ (C n).card), Nat.cast_one]
      linarith
    have hsmall : 3 * ⌊c * n⌋₊ < n := by
      apply (Nat.cast_lt (α := ℝ)).mp
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith [mul_lt_mul_of_pos_right hc' hn']
    obtain ⟨hgcd, h2, h3, hX⟩ :=
      ramp_lev_finite hdvd hmiss hsub hmem hsmall hsize hdense (by exact_mod_cast hcov.le)
    refine ⟨hgcd, (div_le_iff₀ hn').mpr ((Nat.cast_le.mpr hX).trans hfloor), ?_, ?_⟩
    · unfold m b
      rw [← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hn']
      exact_mod_cast h2
    · unfold m b X
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← mul_div_assoc, ← mul_div_assoc,
        mul_one, ← add_div, le_div_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne', one_mul]
      exact_mod_cast h3
  have hlo : ∀ᶠ n in (U : Filter ℕ), (20 * m n + 1 - 17 * (1 / (n : ℝ))) / 8 ≤ X n :=
    hb.mono fun _ h => by linarith [h.2.2.1, h.2.2.2]
  have hlim := (((hC.const_mul 20).add_const 1).sub (hone.const_mul 17)).div_const 8
  have heq : p = (2 * c - 1 / 4) / 5 := by
    have h := le_of_tendsto hlim (hlo.and hb |>.mono fun _ h => h.1.trans h.2.2.1)
    linarith
  have hX : Tendsto X U (𝓝 c) := by
    rw [show (20 * p + 1 - 17 * 0) / 8 = c by linarith] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hlo
      (hb.mono fun _ h => h.2.1)
  refine ⟨heq, hb.mono fun _ h => h.1, hX, ?_⟩
  have hlow := (hC.const_mul 3).sub hone
  have hhigh := ((((hX.const_mul 8).add (hone.const_mul 15)).sub (hC.const_mul 14)).sub_const 1).div_const 2
  rw [sub_zero] at hlow
  rw [show (8 * c + 15 * 0 - 14 * p - 1) / 2 = 3 * p by linarith] at hhigh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
  · exact hb.mono fun _ h => sub_le_iff_le_add.mpr h.2.2.1
  · filter_upwards [hb] with n h
    change b n ≤ (8 * X n + 15 * (1 / n) - 14 * m n - 1) / 2
    linarith [h.2.2.2]

end Erdos361.Reciprocal
