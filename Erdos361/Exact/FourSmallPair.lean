module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reverse windows at equality in the quarter bound

Take a positive remainder, allowing a full period when the cutoff
is an integer multiple of the minimum scale. Trimming just under a
quarter of this remainder gives a strict excess in one pair. Its
physical tail can start arbitrarily close to the cutoff.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The two reversed endpoints meet the omission budget and give a
tail threshold strictly below any prescribed point above the cutoff. -/
theorem four_small_pair {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s z : ℝ} {K : ℕ} (hP : StandingProfile l S P a)
    (ha : 0 < a) (hKa : (K : ℝ) * a < s) (haK : s ≤ ((K : ℝ) + 1) * a)
    (hroom : 3 * s - 1 < ((K : ℝ) - 1) * a) (hmass : s / 4 ≤ P s) (hz : s < z) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 2 * (u + v) ≤ 1 + a ∧
      u + v - 3 * a / 2 < z ∧ a / 2 < windowMass P a u + windowMass P a v := by
  let r := s - (K : ℝ) * a
  have hr : 0 < r := sub_pos.mpr hKa
  have hra : r ≤ a := by dsimp [r]; linarith
  let ε := min r (min (((K : ℝ) - 1) * a - (3 * s - 1)) (z - s))
  have hε : 0 < ε := lt_min hr (lt_min (sub_pos.mpr hroom) (sub_pos.mpr hz))
  have hεr : ε ≤ r := min_le_left ..
  have hεa : ε ≤ ((K : ℝ) - 1) * a - (3 * s - 1) :=
    (min_le_right ..).trans (min_le_left ..)
  have hεz : ε ≤ z - s := (min_le_right ..).trans (min_le_right ..)
  let δ := (r - ε) / 4
  have hδ : 0 ≤ δ := by dsimp [δ]; linarith
  have hδr : 4 * δ < r := by dsimp [δ]; linarith
  let t (i : Fin K) := s - δ - (i.val : ℝ) * a
  have ht (i : Fin K) : 0 ≤ t i := by
    have hi : (i.val : ℝ) + 1 ≤ K := by exact_mod_cast (Nat.succ_le_of_lt i.isLt)
    have hiA := mul_le_mul_of_nonneg_right hi ha.le
    dsimp [t, r] at *
    nlinarith
  have hsite := Shared.profile_sub_le hP.toIsProfile (show s - δ ≤ s by linarith)
  have hbottom : P (s - δ - (K : ℝ) * a) = 0 := by
    apply Shared.profileZeroBelowScale l S P a hP.toIsProfile hP.scale
    dsimp [r] at hra
    linarith
  have hsum : ∑ i : Fin K, windowMass P a (t i) = P (s - δ) := by
    let f (j : ℕ) := P (s - δ - (j : ℝ) * a)
    have htel (m : ℕ) : ∑ j ∈ Finset.range m, (f j - f (j + 1)) = f 0 - f m := by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    calc
      ∑ i : Fin K, windowMass P a (t i) = ∑ i : Fin K, (f i - f (i.val + 1)) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [windowMass, t, f, Nat.cast_add, Nat.cast_one]
        congr 2
        ring
      _ = f 0 - f K := (Fin.sum_univ_eq_sum_range (fun j => f j - f (j + 1)) K).trans (htel K)
      _ = P (s - δ) := by simp [f, hbottom]
  have hp : (K : ℝ) * a / 4 < P (s - δ) := by
    dsimp [r] at hδr
    linarith
  have hrev : ∑ i : Fin K, windowMass P a (t i.rev) = ∑ i : Fin K, windowMass P a (t i) := by
    simpa only [Fin.revPerm_apply] using
      (Equiv.sum_comp (@Fin.revPerm K) (fun i => windowMass P a (t i)))
  have hpair : ∃ i : Fin K, a / 2 < windowMass P a (t i) + windowMass P a (t i.rev) := by
    by_contra! h
    have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K))) (fun i _ => h i)
    rw [Finset.sum_add_distrib, hrev, hsum] at H
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H
    linarith
  obtain ⟨i, hi⟩ := hpair
  have hri : (i.val : ℝ) + (i.rev.val : ℝ) + 1 = K := by
    exact_mod_cast (show i.val + i.rev.val + 1 = K by
      rw [Fin.val_rev]
      have := i.isLt
      omega)
  have htotal : t i + t i.rev = 2 * (s - δ) - ((K : ℝ) - 1) * a := by
    dsimp only [t]
    nlinarith [congrArg (· * a) hri]
  have hdouble : 2 * (t i + t i.rev) ≤ 1 + a := by
    rw [htotal]
    dsimp [δ, r]
    linarith
  refine ⟨t i, t i.rev, ht i, ht i.rev, hdouble, ?_, hi⟩
  rw [htotal]
  dsimp [δ, r] at *
  linarith

end Erdos361.Reciprocal
