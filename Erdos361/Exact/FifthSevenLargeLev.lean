module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Exact.FifthSevenLargeFinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Limiting equality on the prime-seven ramp

Between one sixth and one fifth, a set attaining the linear bound
has full limiting span and triple growth after adjoining zero.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

/-- The density of the prime-seven construction forces equality in
the first six Lev increments, also after discarding o(n) members. -/
theorem fifth_seven_lev {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {C : ℕ → Finset ℕ} {c p : ℝ}
    (hU : (U : Filter ℕ) ≤ atTop) (hc : 1 / 6 < c) (hc' : c < 1 / 5)
    (hp : (2 * c - 1 / 6) / 7 ≤ p)
    (hC : Tendsto (fun n => ((C n).card : ℝ) / n) U (𝓝 p))
    (hgood : ∀ᶠ n in U, 60 ∣ n ∧ n ∉ S n ∧
      C n ⊆ Finset.Icc 1 ⌊c * n⌋₊ ∧ (∀ x ∈ C n, x ∈ S n)) :
    p = (2 * c - 1 / 6) / 7 ∧ (∀ᶠ n in U, (C n).gcd id = 1) ∧
    Tendsto (fun n => (((C n).sup id : ℕ) : ℝ) / n) U (𝓝 c) ∧
    Tendsto (fun n => (((insert 0 (C n)) + (insert 0 (C n))).card : ℝ) / n)
      U (𝓝 (3 * p)) := by
  let m (n : ℕ) := ((C n).card : ℝ) / n
  let X (n : ℕ) := (((C n).sup id : ℕ) : ℝ) / n
  let b (n : ℕ) := ((insert 0 (C n) + insert 0 (C n)).card : ℝ) / n
  have hone : Tendsto (fun n : ℕ => 1 / (n : ℝ)) U (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hU
  have hb : ∀ᶠ n in (U : Filter ℕ), (C n).gcd id = 1 ∧ X n ≤ c ∧
      3 * m n ≤ b n + 1 / n ∧ 2 * b n + 36 * m n + 1 ≤ 12 * X n + 37 * (1 / n) := by
    filter_upwards [hgood, hU (eventually_gt_atTop 0),
      ((hC.sub hone).const_mul 7).eventually (lt_mem_nhds (by linarith : c < 7 * (p - 0))),
      (hC.const_mul 42).eventually (lt_mem_nhds (by linarith : 1 < 42 * p))]
        with n hg hn hd hcov
    obtain ⟨hdvd, hmiss, hsub, hmem⟩ := hg
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hfloor := Nat.floor_le (show 0 ≤ c * n from mul_nonneg (by linarith) hn'.le)
    rw [← sub_div, ← mul_div_assoc, lt_div_iff₀ hn'] at hd
    rw [← mul_div_assoc, lt_div_iff₀ hn', one_mul] at hcov
    have hsize : 2 ≤ (C n).card := by
      have h : 1 < ((C n).card : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) ⌊c * n⌋₊]
      exact_mod_cast h
    have hdense : ⌊c * n⌋₊ ≤ 7 * ((C n).card - 1) := by
      apply (Nat.cast_le (α := ℝ)).mp
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ (C n).card), Nat.cast_one]
      linarith
    have hsmall : 5 * ⌊c * n⌋₊ < n := by
      apply (Nat.cast_lt (α := ℝ)).mp
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith [mul_lt_mul_of_pos_right hc' hn']
    obtain ⟨hgcd, h2, h3, hX⟩ :=
      fifth_seven_lev_finite hdvd hmiss hsub hmem hsmall hsize hdense (by exact_mod_cast hcov.le)
    refine ⟨hgcd, (div_le_iff₀ hn').mpr ((Nat.cast_le.mpr hX).trans hfloor), ?_, ?_⟩
    · unfold m b
      rw [← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hn']
      exact_mod_cast h2
    · unfold m b X
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← mul_div_assoc, ← mul_div_assoc,
        mul_one, ← add_div, le_div_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne', one_mul]
      exact_mod_cast h3
  have hlo : ∀ᶠ n in (U : Filter ℕ), (42 * m n + 1 - 39 * (1 / (n : ℝ))) / 12 ≤ X n :=
    hb.mono fun _ h => by linarith [h.2.2.1, h.2.2.2]
  have hlim := (((hC.const_mul 42).add_const 1).sub (hone.const_mul 39)).div_const 12
  have heq : p = (2 * c - 1 / 6) / 7 := by
    have h := le_of_tendsto hlim (hlo.and hb |>.mono fun _ h => h.1.trans h.2.2.1)
    linarith
  have hX : Tendsto X U (𝓝 c) := by
    rw [show (42 * p + 1 - 39 * 0) / 12 = c by linarith] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hlo
      (hb.mono fun _ h => h.2.1)
  refine ⟨heq, hb.mono fun _ h => h.1, hX, ?_⟩
  have hlow := (hC.const_mul 3).sub hone
  have hhigh := ((((hX.const_mul 12).add (hone.const_mul 37)).sub (hC.const_mul 36)).sub_const 1).div_const 2
  rw [sub_zero] at hlow
  rw [show (12 * c + 37 * 0 - 36 * p - 1) / 2 = 3 * p by linarith] at hhigh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
  · exact hb.mono fun _ h => sub_le_iff_le_add.mpr h.2.2.1
  · filter_upwards [hb] with n h
    change b n ≤ (12 * X n + 37 * (1 / n) - 36 * m n - 1) / 2
    linarith [h.2.2.2]

end Erdos361.Reciprocal
