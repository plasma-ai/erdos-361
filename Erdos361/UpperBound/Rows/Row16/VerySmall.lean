module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.A9.Anchor
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row16.R40Pair
import Erdos361.UpperBound.Rows.Row2.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Row 16 late cutoffs at very small minima -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Row16

/-- From a zero limiting least period one may choose multiples of the actual
least elements with limiting size exactly one two-hundredth. -/
theorem exists_rounded_period {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (hP : StandingProfile U S P 0) (hx : ∀ᶠ n in U, 0 < leastPositive (S n)) :
    ∃ y, IsActualPeriod U S y (1 / 200) := by
  let x (n : ℕ) := leastPositive (S n)
  let A (n : ℕ) := ⌊(1 / 200 : ℝ) * n⌋₊
  let y (n : ℕ) := (A n / x n + 1) * x n
  have hA : Tendsto (fun n : ℕ => (A n : ℝ) / n) U (𝓝 (1 / 200)) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le (by norm_num)))
  have hclose : ∀ᶠ n in U, A n < y n ∧ y n ≤ A n + x n := by
    filter_upwards [hx] with n hn
    have hdiv := Nat.div_add_mod (A n) (x n)
    rw [Nat.mul_comm (x n) (A n / x n)] at hdiv
    have hrem := Nat.mod_lt (A n) (show 0 < x n from hn)
    dsimp only [y]
    rw [Nat.add_mul, one_mul]
    omega
  refine ⟨y, ?_, ?_, by norm_num⟩
  · filter_upwards [hx] with n hn
    exact (S n).nsmul_mem (Row2.leastPositive_mem hn) (A n / x n + 1)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hA (by simpa using hA.add hP.scale) ?_ ?_
    · filter_upwards [hclose] with n hn
      exact div_le_div_of_nonneg_right (by exact_mod_cast hn.1.le) (Nat.cast_nonneg n)
    · filter_upwards [hclose] with n hn
      rw [← add_div, ← Nat.cast_add]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hn.2) (Nat.cast_nonneg n)

private theorem doubled_trim_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s Y : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 8 / 27 ≤ s) (ha₀ : 0 ≤ a) (haY : a ≤ Y)
    (hy : IsActualPeriod U S y Y) (hY : Y ≤ (2 / 3) * (1 / 3 - s)) :
    P s ≤ (2 * s - 1 / 6) / 7 := by
  let q := (4 * s - 1 + Y) / (2 * Y)
  let K := ⌈q⌉₊
  let A := s - (K : ℝ) * Y
  have hY₀ := hy.pos
  have h2Y : 0 < 2 * Y := by linarith only [hY₀]
  have hq : 0 ≤ q := by
    apply div_nonneg _ h2Y.le
    linarith only [hs₀, hY₀]
  have hleft := (div_le_iff₀ h2Y).mp (Nat.le_ceil q)
  change 4 * s - 1 + Y ≤ (K : ℝ) * (2 * Y) at hleft
  have hqY : q * (2 * Y) = 4 * s - 1 + Y := by dsimp [q]; exact div_mul_cancel₀ _ h2Y.ne'
  have hupper := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hq) h2Y
  rw [add_mul, hqY, one_mul] at hupper
  have hA₀ : 1 / 6 ≤ A := by dsimp [A, K]; linarith only [hupper, hY]
  have hA₁ : A ≤ 5 / 24 := by dsimp [A, K, q] at hleft ⊢; linarith only [hleft, hs₀, hY₀]
  have haA : a ≤ A := by linarith only [haY, hY, hs₀, hA₀]
  have hp := (anchorA9 hA₀ hA₁).profile_le hP hS ha₀ haA
  let t (i : Fin K) := s - (i.val : ℝ) * Y
  have hsum : ∑ i : Fin K, windowMass P Y (t i) = P s - P A := by
    rw [← sum_windowMass_range P Y s K, ← Fin.sum_univ_eq_sum_range]
  have hrev : ∑ i : Fin K, windowMass P Y (t i.rev) = ∑ i : Fin K, windowMass P Y (t i) := by
    simpa only [Fin.revPerm_apply, Function.comp_apply] using
      (Equiv.sum_comp (@Fin.revPerm K) (windowMass P Y ∘ t))
  have hpair (i : Fin K) : windowMass P Y (t i) + windowMass P Y (t i.rev) ≤ (4 / 7) * Y := by
    have hiK : (i.val : ℝ) + ((Fin.rev i).val : ℝ) + 1 = (K : ℝ) := by
      exact_mod_cast (show i.val + (Fin.rev i).val + 1 = K by
        rw [Fin.val_rev]
        have := i.isLt
        omega)
    have ht (j : Fin K) : 0 ≤ t j := by
      have hJ : (j.val : ℝ) ≤ K := Nat.cast_le.mpr j.isLt.le
      dsimp [t]
      dsimp [A] at hA₀
      linarith only [hA₀, mul_le_mul_of_nonneg_right hJ hY₀.le]
    have hb : 2 * (t i + t i.rev) ≤ 1 + Y := by
      change 2 * ((s - (i.val : ℝ) * Y) + (s - ((Fin.rev i).val : ℝ) * Y)) ≤ 1 + Y
      linarith only [hleft, congrArg (fun j : ℝ => j * Y) hiK]
    have h60 := hS.mono fun _ hn => hn.1
    rcases le_total (t i) (t i.rev) with h | h
    · simpa [pairRate, pairRateFraction] using
        r40_pair_window hP hy h60 (h := 2) (by decide) (by decide) (ht i) h (by norm_num; exact hb)
    · simpa [pairRate, pairRateFraction, add_comm] using
        r40_pair_window hP hy h60 (h := 2) (by decide) (by decide) (ht i.rev) h
          (by norm_num; rwa [add_comm])
  have htot := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpair i
  rw [Finset.sum_add_distrib, hrev, hsum] at htot
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
  dsimp [A] at hp htot
  linarith only [hp, htot]

/-- A9 and the generic four-slot cap prove the late small-minimum corner,
including minimum zero. -/
theorem very_small_scaled {s : ℝ} (hs₀ : 8 / 27 ≤ s) (hs₁ : s ≤ 19 / 60) :
    ScaledPrefixBound 60 s ((2*s-1/6)/7) 0 ((2 / 3) * (1 / 3 - s)) := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS ha₀ _ ha₁ hex
  have hx := hS.mono fun _ hn => hn.2
  by_cases ha : 0 < a
  · exact hex.not_ge (doubled_trim_profile hP hS hs₀ ha₀ le_rfl (leastPositive_actualPeriod hP ha) ha₁)
  have h0 : a = 0 := le_antisymm (le_of_not_gt ha) ha₀
  subst a
  obtain ⟨y, hy⟩ := exists_rounded_period hP hx
  exact hex.not_ge (doubled_trim_profile hP hS hs₀ le_rfl (by norm_num) hy
    (by linarith only [hs₁]))

end Erdos361.Row16
