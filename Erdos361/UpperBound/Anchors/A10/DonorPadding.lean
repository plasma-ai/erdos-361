module

public import Erdos361.UpperBound.Anchors.A10.Donor
import Mathlib.Tactic.Linarith

/-! # Padding a translated donor interval along its lattice -/

@[expose] public section

open Filter Topology

namespace Erdos361.A10

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}

/-- A compatible donor interval starting before the target cannot span a positive period
that preserves its lattice. -/
theorem PrefixDonor.no_padded (D : PrefixDonor U S P a t) (hP : StandingProfile U S P a)
    {h : ℕ} {y : ℕ → ℕ} {Y : ℝ} (hh : 2 * D.k ≤ h) (hy : IsActualPeriod U S y Y)
    (hclass : ∀ᶠ n : ℕ in U, (n : ZMod D.d) = h * D.r) (hdiv : ∀ᶠ n in U, D.d ∣ y n) :
    ¬ (D.left h < 1 ∧ Y < D.right h - D.left h) := by
  rintro ⟨hleft, hwidth⟩
  have hleft' := (D.lower_limit h).eventually (gt_mem_nhds hleft)
  have hwidth' := hy.tendsto.eventually_lt ((D.upper_limit h).sub (D.lower_limit h)) hwidth
  have hpos := hy.tendsto.eventually (lt_mem_nhds hy.pos)
  have hhit : ∀ᶠ n in U, n ∈ S n := by
    filter_upwards [D.contains h hh, hleft', hwidth', hclass, hdiv, hy.mem, hpos,
      hP.le_atTop (eventually_gt_atTop 0)] with n hmem hLn hwn hcn hdn hyn hyn0 hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hL : D.lower h n ≤ n := by
      have h0 := (div_lt_iff₀ hnR).mp hLn
      exact_mod_cast (show (D.lower h n : ℝ) ≤ n by linarith)
    have hy0 : 0 < y n := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hyn0
    have hw : (y n : ℝ) < D.upper h n - D.lower h n := by
      rw [← sub_div] at hwn
      linarith [(div_lt_div_iff_of_pos_right hnR).mp hwn]
    let z := D.lower h n + (n - D.lower h n) % y n
    let q := (n - D.lower h n) / y n
    have hzn : z + y n * q = n := by
      have hm := Nat.mod_add_div (n - D.lower h n) (y n)
      dsimp [z, q]
      omega
    have hmod : (z : ZMod D.d) = n := by
      calc
        _ = (z : ZMod D.d) + (y n : ZMod D.d) * (q : ZMod D.d) := by
          rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdn, zero_mul, add_zero]
        _ = n := by rw [← Nat.cast_mul, ← Nat.cast_add, hzn]
    have hzL : D.lower h n ≤ z := Nat.le_add_right _ _
    have hzU : (z : ℝ) ≤ D.upper h n := by
      have hm : ((n - D.lower h n) % y n : ℝ) < y n := by
        exact_mod_cast Nat.mod_lt (n - D.lower h n) hy0
      dsimp only [z]
      push_cast
      linarith
    have hz := hmem z (hmod.trans hcn) hzL hzU
    have hpad : z + y n * q ∈ S n := (S n).add_mem hz
      (by simpa [smul_eq_mul, Nat.mul_comm] using (S n).nsmul_mem hyn q)
    rwa [hzn] at hpad
  obtain ⟨n, hn, hm⟩ := (hP.omits.and hhit).exists
  exact hn hm

end Erdos361.A10
