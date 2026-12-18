module

public import Erdos361.UpperBound.Rows.Row25.High
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Rows.Row3.PowerLayers
import Erdos361.UpperBound.Shared.Window
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Divided targets and grouped periods for Row 25

A divisor of the omitted target is also omitted. The pure rows can therefore
use the budget for this smaller target and the period of a group of windows.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row25

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The normalized divided target, with the arithmetic class used in the pure word. -/
theorem high_dividedTarget (hP : StandingProfile U S P a)
    (h4620 : ∀ᶠ n in U, 4620 ∣ n) {q : ℕ} (hq : 0 < q) (hqD : q ∣ 4620) :
    Tendsto (fun n : ℕ => ((n / q : ℕ) : ℝ) / n) U (𝓝 (1 / (q : ℝ))) ∧
      ∀ᶠ n in U, n / q ∉ S n ∧ 4620 / q ∣ n / q := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [h4620, hP.le_atTop (eventually_gt_atTop 0)] with n hn hn0
    have heq : ((n / q : ℕ) : ℝ) * q = n := by
      exact_mod_cast Nat.div_mul_cancel (hqD.trans hn)
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
    rw [show ((n / q : ℕ) : ℝ) = (n : ℝ) / q from (eq_div_iff hqR).mpr heq,
      div_right_comm, div_self hnR]
  · filter_upwards [h4620, hP.omits] with n hn hmiss
    refine ⟨fun hmem => hmiss ?_, (Nat.div_dvd_div_iff_right hqD (hqD.trans hn)).mpr hn⟩
    simpa only [Nat.nsmul_eq_mul, Nat.mul_div_cancel' (hqD.trans hn)] using
      (S n).nsmul_mem hmem q

/-- A positive number of copies of the least member is an actual period. -/
theorem high_groupPeriod (hP : StandingProfile U S P a) (ha : 0 < a) {p : ℕ} (hp : 0 < p) :
    IsActualPeriod U S (fun n => p * leastPositive (S n)) ((p : ℝ) * a) := by
  have hx := leastPositive_actualPeriod hP ha
  refine ⟨hx.mem.mono (fun n hn => ?_), ?_, mul_pos (Nat.cast_pos.mpr hp) ha⟩
  · simpa only [Nat.nsmul_eq_mul] using (S n).nsmul_mem hn p
  · simpa only [Nat.cast_mul, ← mul_div_assoc] using hx.tendsto.const_mul (p : ℝ)

/-- At a frozen quotient, the window mass packs into the occupied labels above the least element. -/
theorem high_window_le_of_support (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    {y T : ℕ → ℕ} {Y t : ℝ} {e : ℕ} [NeZero e] {B : Finset (ZMod e)}
    (hY : 0 ≤ Y) (ht : a ≤ t)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hB : ∀ᶠ n in U, e ∣ y n ∧
      (rowResidues (S n) (y n) (T n)).image (ZMod.cast : ZMod (y n) → ZMod e) = B) :
    windowMass P Y t * e ≤ B.card * min Y (t - a) := by
  classical
  have hlab : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ T n → (z : ZMod e) ∈ B := by
    filter_upwards [hB] with n hn z hz hzT
    rw [← hn.2]
    exact Finset.mem_image.mpr ⟨_, natCast_mem_rowResidues hz hzT, ZMod.cast_natCast hn.1 z⟩
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  rcases le_total (t - Y) a with hle | hle
  · have hl := Row3.window_layer hP hT hlab ha ht le_rfl
    rw [windowMass, hzero _ hle, min_eq_right (by linarith)]
    rwa [hzero a le_rfl] at hl
  · have hl := Row3.window_layer hP hT hlab (ha.trans hle) (by linarith) le_rfl
    rw [windowMass, min_eq_left (by linarith)]
    rwa [sub_sub_cancel] at hl

end Erdos361.Row25
