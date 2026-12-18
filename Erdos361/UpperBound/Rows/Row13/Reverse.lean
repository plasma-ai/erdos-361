module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reverse windows at a positive minimum scale -/

@[expose] public section

open Filter
open scoped BigOperators

namespace Erdos361

/-- If a positive minimum scale permits at least three windows, excess over the quarter
bound gives a reverse pair with combined mass above half a period. Its double fits the
omission budget, and the resulting complementary budget is at least `17 * s / 12`. -/
theorem exists_row13_reversePair {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile l S P a) (ha : 0 < a)
    (has : 3 * a ≤ s) (hs : s ≤ 2 / 5) (hexcess : s / 4 < P s) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 2 * (u + v) ≤ 1 + a ∧
      1 - s - a / 2 ≤ 1 - (u + v) + 3 * a / 2 ∧
      17 * s / 12 ≤ 1 - (u + v) + 3 * a / 2 ∧
      1 - (u + v) + 3 * a / 2 < 1 ∧
      a / 2 < windowMass P a u + windowMass P a v := by
  let K : ℕ := ⌊s / a⌋₊
  have hs0 : 0 ≤ s := by linarith
  have hK : 3 ≤ K := Nat.le_floor ((le_div_iff₀ ha).mpr (by simpa using has))
  have hK' : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have hKa : (K : ℝ) * a ≤ s := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hs0 ha.le))
  have haK : s < ((K : ℝ) + 1) * a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  let r := s - (K : ℝ) * a
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hra : r < a := by dsimp [r]; nlinarith
  let δ := max 0 (4 * s - 1 - (2 * (K : ℝ) - 1) * a) / 4
  have hδ : 0 ≤ δ := div_nonneg (le_max_left _ _) (by norm_num)
  have hKpos : 0 < (K : ℝ) + 1 := by linarith
  have htrim : 3 * s - 1 ≤ ((K : ℝ) - 1) * a := by
    have hcut : (3 * s - 1) * ((K : ℝ) + 1) ≤ ((K : ℝ) - 1) * s := by
      nlinarith [mul_nonneg (show 0 ≤ (K : ℝ) - 3 by linarith) (show 0 ≤ 1 - 2 * s by linarith)]
    apply le_of_mul_le_mul_right _ hKpos
    calc
      (3 * s - 1) * ((K : ℝ) + 1) ≤ ((K : ℝ) - 1) * s := hcut
      _ ≤ ((K : ℝ) - 1) * (((K : ℝ) + 1) * a) :=
        mul_le_mul_of_nonneg_left haK.le (by linarith)
      _ = ((K : ℝ) - 1) * a * ((K : ℝ) + 1) := by ring
  have hδr : 4 * δ ≤ r := by
    have h : max 0 (4 * s - 1 - (2 * (K : ℝ) - 1) * a) ≤ r :=
      max_le hr (by dsimp [r]; nlinarith)
    dsimp [δ]
    linarith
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
    have h := le_max_right 0 (4 * s - 1 - (2 * (K : ℝ) - 1) * a)
    dsimp [δ]
    linarith
  have hlength : 1 - s - a / 2 ≤ 1 - (t i + t i.rev) + 3 * a / 2 := by
    rw [htotal]
    dsimp [r] at hra
    nlinarith
  refine ⟨t i, t i.rev, ht i, ht i.rev, hdouble, hlength, by linarith, ?_, hi⟩
  rw [htotal]
  dsimp [r] at hδr
  nlinarith

end Erdos361
