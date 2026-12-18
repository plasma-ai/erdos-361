module

public import Erdos361.Exact.OuterProfileData
import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Erdos361.UpperBound.Outer.LowBands.Packing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith

/-! # The prime case of two residue classes below one sixth -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
  {k p : ℕ} {u : ZMod p}

/-- The zero label is dense, so at most `p - 1` copies of the other label
give a packing inequality. A deficit at zero would make the bound strict. -/
private theorem outer_two_prime_rows [Fact p.Prime] {b : ZMod p} {μ : ZMod p → ℝ}
    (hp : 3 < p) (hu : u ≠ 0) (hs : 1 / ((p : ℝ) - 1) < s)
    (hrows : PackingRows p {0, u} b s μ)
    (hm : 2 * s - 1 / ((p : ℝ) - 1) ≤ μ 0 + μ u) :
    μ 0 + μ u = 2 * s - 1 / ((p : ℝ) - 1) ∧ μ 0 = s := by
  have hp' : (3 : ℝ) < p := by exact_mod_cast hp
  have hp₁ : 0 < (p : ℝ) - 1 := by linarith
  have hsparse := two_mul_le_of_twoLabels hp.le hrows (Finset.Subset.refl _) hu
  have hdense : s < 2 * μ 0 := by linarith
  let m := (b * u⁻¹).val
  have hmb : (m : ZMod p) * u = b := by
    unfold m
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hu, mul_one]
  have hmp : (m : ℝ) ≤ (p : ℝ) - 1 := by
    have hm' : m + 1 ≤ p := ZMod.val_lt _
    exact le_sub_iff_add_le.mpr (by exact_mod_cast hm')
  have hrow := hrows.zero hdense (List.replicate m u) (fun c hc => by
    rw [List.eq_of_mem_replicate hc]
    simp) (by rw [List.sum_replicate, nsmul_eq_mul, hmb])
  simp only [List.map_replicate, List.sum_replicate, List.length_replicate, nsmul_eq_mul] at hrow
  have hgap : 1 + ((p : ℝ) - 3) * (s - μ 0) ≤
      (2 * s - (μ 0 + μ u)) * (p - 1) := by
    linarith only [hrow, mul_le_mul_of_nonneg_right hmp (sub_nonneg.mpr (hrows.le u))]
  have hbound : (2 * s - (μ 0 + μ u)) * (p - 1) ≤ (1 : ℝ) :=
    (le_div_iff₀ hp₁).mp (by linarith)
  have hzero : μ 0 = s := by
    by_contra h
    have hpos := mul_pos (sub_pos.mpr hp') (sub_pos.mpr ((hrows.le 0).lt_of_ne h))
    linarith
  rw [hzero, sub_self, mul_zero, add_zero] at hgap
  have hdef := (div_le_iff₀ hp₁).mpr hgap
  exact ⟨by linarith, hzero⟩

/-- At a prime modulus the competitive lower bound is sharp, and
the zero class has full limiting mass through the cutoff. -/
theorem outer_two_prime (D : OuterProfileData U S P a s k) (hp : p.Prime)
    (hl : k + 2 ≤ p) (hu : p ≤ outerPrimeLimit k) (hunit : IsUnit u)
    (hrow : ∀ᶠ n : ℕ in U, p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧
      rowResidues (S n) p ⌊s * n⌋₊ = {0, u}) :
    OuterProfileShape U S P s k := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp₃ : 3 < p := by have := D.hk; omega
  have hs : 1 / ((p : ℝ) - 1) < s := by
    have hl' : (k : ℝ) + 2 ≤ p := by exact_mod_cast hl
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) D.hl
  have hs₀ := D.ha.trans D.hs
  have hn := hrow.mono fun _ h => h.2.1
  obtain ⟨b, hb⟩ := eventually_targetLabel U p
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U hs₀ p
  have hrows := packingRows_of_profile D.hP hp.pos hs₀ D.hs (hrow.mono fun _ h => h.1)
    hL (hrow.mono fun _ h => h.2.2) hb
  have hsum := sum_labelMass D.hP.toIsProfile hL
  rw [sum_eq_of_twoLabels hrows (Finset.Subset.refl _) hunit.ne_zero] at hsum
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hm := (div_le_iff₀ hp₀).mp (D.hprime p hp hl hu hn)
  obtain ⟨heq, hzero⟩ := outer_two_prime_rows hp₃ hunit.ne_zero hs hrows (by linarith)
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, hl, hu, hn, ?_, μ, lam, hL, hzero⟩)))
  exact (eq_div_iff hp₀.ne').mpr (by linarith)

end Erdos361.Reciprocal
