module

public import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Hits
import Mathlib.Tactic.Linarith

/-! # Shifted retained donors for Row 15 -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row15

/-- Adding copies of the least element shifts a donor interval to the target lattice
when the sum of the original and added arities is divisible by its step. -/
theorem no_shifted_straddle {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a)
    (D : A10.PrefixDonor U S P a t) {h j : ℕ} (hh : 2 * D.k ≤ h)
    (hdh : D.d ∣ h + j) (hdn : ∀ᶠ n in U, D.d ∣ n) :
    ¬ (D.left h + j * a < 1 ∧ 1 < D.right h + j * a) := by
  rintro ⟨hL, hR⟩
  let x (n : ℕ) := leastPositive (S n)
  let w (n : ℕ) := j * x n
  have hx := leastPositive_actualPeriod hP ha
  have hw : Tendsto (fun n => (w n : ℝ) / n) U (𝓝 (j * a)) := by
    simpa only [w, Nat.cast_mul, mul_div_assoc] using hP.scale.const_mul (j : ℝ)
  have hlow : Tendsto (fun n => ((D.lower h n : ℝ) + (w n : ℝ)) / n) U
      (𝓝 (D.left h + j * a)) := by
    simpa only [add_div, A10.PrefixDonor.left] using (D.lower_limit h).add hw
  have hhigh : Tendsto (fun n => (D.upper h n + (w n : ℝ)) / n) U
      (𝓝 (D.right h + j * a)) := by
    simpa only [add_div, A10.PrefixDonor.right] using (D.upper_limit h).add hw
  have hc : (h : ZMod D.d) + (j : ZMod D.d) = 0 := by
    rw [← Nat.cast_add]
    exact (ZMod.natCast_eq_zero_iff (h + j) D.d).mpr hdh
  have hhit : ∀ᶠ n in U, n ∈ S n := Shared.strictStraddle U S D.d
    (fun n => (D.lower h n : ℝ) + w n) (fun n => D.upper h n + w n)
    _ _ hP.le_atTop hlow hhigh hL hR (by
      filter_upwards [D.contains h hh, D.least_class, hx.mem, hdn] with n hmem hclass hxS hd
      intro z hlo hhi hz
      have hwl : w n ≤ z := by
        have hnonneg : (0 : ℝ) ≤ D.lower h n := Nat.cast_nonneg _
        exact_mod_cast (show (w n : ℝ) ≤ (z : ℝ) by linarith only [hlo, hnonneg])
      have hzl : D.lower h n ≤ z - w n := by
        have hnat : D.lower h n + w n ≤ z := by exact_mod_cast hlo
        omega
      have hzu : (↑(z - w n) : ℝ) ≤ D.upper h n := by rw [Nat.cast_sub hwl]; linarith
      have hzc : (↑(z - w n) : ZMod D.d) = h * D.r := by
        rw [Nat.cast_sub hwl]
        change (z : ZMod D.d) - (↑(j * leastPositive (S n)) : ZMod D.d) = h * D.r
        rw [Nat.cast_mul, hclass, sub_eq_iff_eq_add, hz,
          (ZMod.natCast_eq_zero_iff n D.d).mpr hd, ← add_mul, hc, zero_mul]
      have hwS : w n ∈ S n := by simpa only [w, x, Nat.nsmul_eq_mul] using (S n).nsmul_mem hxS j
      rw [← Nat.sub_add_cancel hwl]
      exact (S n).add_mem (hmem (z - w n) hzc hzl hzu) hwS)
  obtain ⟨n, hno, hyes⟩ := (hP.omits.and hhit).exists
  exact hno hyes

end Erdos361.Row15
