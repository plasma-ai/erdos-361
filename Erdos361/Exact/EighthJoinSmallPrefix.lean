module

public import Erdos361.Exact.EighthJoinData
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.Rows.Row19.SplitWords
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two windows at the switch at twenty-three sixtieths

Use twice the minimum as period. If the projected triple saturates,
only label zero occurs below the purity height. The remaining part
of the shorter prefix uses at most one third of the labels, rounded
up by one third.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- In the saturated case count the two pieces of the prefix on
opposite sides of the purity height. -/
private theorem eighth_join_small_saturated (D : EighthJoinData U S P a)
    (hl : 1 / 12 ≤ a) (hu : a ≤ 8 / 85)
    {y : ℕ → ℕ} (hy : IsActualPeriod U S y (2 * a)) :
    windowMass P (2 * a) (23 / 60) ≤ 2 * a / 3 := by
  by_contra! h
  let s : ℝ := 23 / 60
  let t := s - 2 * a
  let δ := 3 * windowMass P (2 * a) s - 2 * a
  have hδ : 0 < δ := by unfold δ s; linarith
  have h420 := D.hS.mono fun _ h => (by decide : 420 ∣ 4620).trans h.1
  have hsum : ∑ _ : Fin 3, s = 3 * s := by simp
  obtain ⟨T, -, hT, hbudget, hnest, -⟩ := inwardTrim U S P _ (2 * a) (fun n => n) 1 3
    (fun _ => s) D.hP.toIsProfile hy (tendsto_natCast_div_self D.hP.le_atTop)
    (by linarith) (fun _ => by unfold s; norm_num) (by rw [hsum]; unfold s; linarith)
  obtain ⟨e, b, A, θ, he, heδ, hθ, hev, ⟨-, he8⟩, ⟨-, hcard, -, hsub⟩, -, -, hpure⟩ :=
    saturatedTriple U S P a _ (2 * a) δ (fun _ => s) T D.hP h420 hy hT hbudget
      (fun i j h => Eventually.of_forall (hnest i j h)) (by simp [δ]) hδ
  have hsame (i : Fin 3) : A i = A 0 := (hsub i 0 le_rfl).antisymm (hsub 0 i le_rfl)
  rw [Fin.sum_univ_three, hsame 1, hsame 2] at hcard
  have hr : 3 * ((A 0).card : ℝ) = e + 1 := by
    exact_mod_cast (show 3 * (A 0).card = e + 1 by omega)
  have he' : (8 : ℝ) ≤ e := by exact_mod_cast he8
  have hgap := mul_le_mul_of_nonneg_right he' hδ.le
  have hcost := (le_div_iff₀ hδ).mp heδ
  let H := 1 - 3 * s + 4 * a + e * δ / 2
  have hHa : a ≤ H := by unfold H s; linarith
  have hH : H ≤ 1 := by unfold H s; linarith
  have hH₀ : 0 ≤ H := by linarith
  have hz : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ ⌊H * n⌋₊ → (z : ZMod e) ∈ ({0} : Finset (ZMod e)) := by
    filter_upwards [hpure, hθ.eventually (gt_mem_nhds (show 0 < e * δ / 2 by linarith)),
      D.hP.le_atTop (eventually_gt_atTop 0)] with n hn hθn hn₀ z hzn hzH
    rw [Finset.mem_singleton]
    by_contra hne
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have hz' : (z : ℝ) ≤ H * n := (Nat.cast_le.mpr hzH).trans (Nat.floor_le (by positivity))
    have hzn' : z ≤ n := by
      exact_mod_cast hz'.trans (mul_le_of_le_one_left hn'.le hH)
    have hx := hn z hzn hzn' hne
    rw [hsum] at hx
    rw [show (1 - 3 * s + 2 * (2 * a) + e * δ) * n = H * n + e * δ / 2 * n by
      unfold H; ring] at hx
    linarith only [hx, hz', (div_lt_iff₀ hn').mp hθn]
  have hfloor := tendsto_div_of_abs_sub_le D.hP.le_atTop
    (Eventually.of_forall (abs_floor_sub_le hH₀))
  have hmin : a ≤ min t H := le_min (by unfold t s; linarith) hHa
  have h₁ := Row19.mul_profile_sub_le_of_labels D.hP.toIsProfile he hfloor hz D.ha hmin
  rw [min_eq_left (min_le_right t H), max_eq_right (sub_nonneg.mpr hmin),
    max_eq_left (sub_nonpos.mpr (min_le_right t H)), Finset.card_singleton, Nat.cast_one,
    profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale a le_rfl] at h₁
  have hA : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ T 0 n → (z : ZMod e) ∈ A 0 := by
    filter_upwards [hev] with n hn z hzn hzT
    rw [← hn.2.2.1 0, ← ZMod.cast_natCast hn.1 z]
    exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hzn hzT)
  have h₂ := Row19.mul_profile_sub_le_of_labels D.hP.toIsProfile he (hT 0) hA
    (D.ha.trans hmin) (min_le_left t H)
  have hts : t ≤ s := by unfold t; linarith
  rw [min_eq_left hts, max_eq_right (sub_nonneg.mpr (min_le_left t H)),
    max_eq_left (sub_nonpos.mpr hts)] at h₂
  have hp : 3 * P t = 1 / 4 - 2 * a - δ := by
    unfold t δ windowMass s
    linarith [D.hm]
  have hsmall : t - min t H ≤ 1 / 30 := by
    rw [min_def]
    split <;> simp only [t, H, s] <;> linarith
  have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mpr he')
    (show 0 ≤ 3 * P t - (t - min t H) by linarith)
  have hcount : 8 * P t ≤ min t H - a + 3 * (t - min t H) := by
    linarith only [h₁, h₂, hmul, congrArg (fun r : ℝ => r * (t - min t H)) hr]
  rcases min_choice t H with hh | hh <;> rw [hh] at hcount <;>
    simp only [t, H, s] at hcount <;> linarith only [hcount, hp, hgap, hcost, hl, hu, hδ]

/-- The bottom prefix retains the plateau mass less two thirds
of the minimum scale. -/
theorem eighth_join_small_prefix (D : EighthJoinData U S P a)
    (hl : 1 / 12 ≤ a) (hu : a < 1 / 10) :
    1 / 12 - 2 * a / 3 ≤ P (23 / 60 - 2 * a) := by
  have hx := leastPositive_actualPeriod D.hP (by linarith)
  have hy : IsActualPeriod U S (fun n => 2 * leastPositive (S n)) (2 * a) := by
    refine ⟨hx.mem.mono fun n hn => ?_, ?_, by linarith⟩
    · simpa using (S n).nsmul_mem hn 2
    · simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hx.tendsto.const_mul 2
  have h420 := D.hS.mono fun _ h => (by decide : 420 ∣ 4620).trans h.1
  have h : windowMass P (2 * a) (23 / 60) ≤ 2 * a / 3 := by
    rcases le_total a (8 / 85) with h | h
    · exact eighth_join_small_saturated D hl h hy
    · exact pureTriple U S P a _ _ _ D.hP h420 hy (by linarith) (by linarith) (by linarith)
  rw [windowMass, D.hm] at h
  linarith

end Erdos361.Reciprocal
