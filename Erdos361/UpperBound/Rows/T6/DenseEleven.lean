module

public import Erdos361.UpperBound.Rows.T6.DenseMass
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The earlier label 11 yields a conductor of order eleven -/

@[expose] public section

open Filter Topology

namespace Erdos361.T6

open Erdos361.Certificates.Dense (conductor)
open Shared

private theorem residue_eleven_of_normalized {u x : ℕ} (hu : IsUnit (u : ZMod 22))
    (hlabel : (u : ZMod 22) * (x : ZMod 22) = 11) : x % 22 = 11 := by
  have hdouble : (2 : ZMod 22) * (x : ZMod 22) = 0 := by
    apply hu.mul_left_cancel
    rw [mul_zero]
    calc
      _ = 2 * ((u : ZMod 22) * (x : ZMod 22)) := by ring
      _ = _ := by rw [hlabel]; decide
  have hdvd : 22 ∣ 2 * x := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_mul]
    exact hdouble
  have hne : x % 22 ≠ 0 := by
    intro h
    rw [← ZMod.natCast_mod x 22, h, Nat.cast_zero, mul_zero] at hlabel
    exact (by decide : (0 : ZMod 22) ≠ 11) hlabel
  rw [Nat.dvd_iff_mod_eq_zero] at hdvd
  omega

/-- An early member of label 11 supplies the missing half of the order-22 zero tail. -/
theorem denseConductor_eleven_of_early_twentyTwo {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    (htail : DenseConductor U S 22)
    (hpoints : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in U,
      ∃ x ∈ S n, x % 22 = 11 ∧ (x : ℝ) ≤ (conductor 11 - conductor 22 + ε) * n) :
    DenseConductor U S 11 := by
  intro ε hε
  have hε₂ : 0 < ε / 2 := by linarith
  have hc₀ : (0 : ℝ) ≤ (conductor 22 : ℝ) := by norm_num [conductor]
  have hc : (conductor 22 : ℝ) ≤ (conductor 11 : ℝ) := by norm_num [conductor]
  filter_upwards [htail (ε / 2) hε₂, hpoints (ε / 2) hε₂] with n ht hp
  intro z hzn hzd hz
  by_cases h : 22 ∣ z
  · have hmargin := mul_le_mul_of_nonneg_right (show (conductor 22 : ℝ) + ε / 2 ≤ conductor 11 + ε
      by linarith) (Nat.cast_nonneg n)
    exact ht z hzn h (hmargin.trans hz)
  obtain ⟨x, hxS, hxmod, hx⟩ := hp
  have hmargin : ((conductor 22 : ℝ) + ε / 2) * n ≤ (z : ℝ) - x := by linarith
  have hxz : x ≤ z := by
    exact_mod_cast (show (x : ℝ) ≤ z by
      linarith [mul_nonneg (show (0 : ℝ) ≤ conductor 22 + ε / 2 by linarith) (Nat.cast_nonneg n)])
  have hzmod : z % 22 = 11 := by
    rw [Nat.dvd_iff_mod_eq_zero] at h hzd
    omega
  have hdvd : 22 ∣ z - x := (Nat.modEq_iff_dvd' hxz).mp (hxmod.trans hzmod.symm)
  have hxtail := ht (z - x) ((Nat.sub_le _ _).trans hzn) hdvd
    (by rwa [Nat.cast_sub hxz])
  exact (Nat.sub_add_cancel hxz) ▸ (S n).add_mem hxtail hxS

/-- A late-eleven support whose first label 11 is early enough contracts to order eleven. -/
theorem DenseMassData.early_eleven_conductor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {u : ℕ} {E : Finset ℕ} (D : DenseMassData U S P a s 22 u E)
    (hP : StandingProfile U S P a) (hu : IsUnit (u : ZMod 22))
    (htail : DenseConductor U S 22) (h11 : 11 ∈ E)
    (hheight : D.height 11 ≤ (conductor 11 : ℝ) - conductor 22) :
    DenseConductor U S 11 ∧ (∀ᶠ n : ℕ in U, ¬ 11 ∣ n) := by
  have htail' := denseConductor_eleven_of_early_twentyTwo htail (by
    intro ε hε
    have h := (D.first_limit 11 h11).eventually
      (gt_mem_nhds (show D.height 11 < (conductor 11 : ℝ) - conductor 22 + ε by linarith))
    filter_upwards [h, D.first_mem_min 11 h11, hP.le_atTop (eventually_gt_atTop 0)] with n hn hm hn₀
    obtain ⟨-, hxS, hx⟩ := mem_labelMembers.mp hm.1
    have hnorm : (u : ZMod 22) * (D.first 11 n : ZMod 22) = 11 := by
      rw [hx, ← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]
      rfl
    exact ⟨D.first 11 n, hxS, residue_eleven_of_normalized hu hnorm,
      (div_le_iff₀ (by exact_mod_cast hn₀ : (0 : ℝ) < n)).mp hn.le⟩)
  refine ⟨htail', ?_⟩
  filter_upwards [htail' (1 / 2) (by norm_num), hP.omits] with n hn hno hd
  apply hno
  exact hn n le_rfl hd (by
    simpa using mul_le_mul_of_nonneg_right
      (show (conductor 11 : ℝ) + 1 / 2 ≤ 1 by norm_num [conductor]) (Nat.cast_nonneg n))

end Erdos361.T6
