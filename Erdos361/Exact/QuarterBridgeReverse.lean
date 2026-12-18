module

public import Erdos361.Exact.FourSmallRightPair
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # Pairing two different rows of windows at the quarter bound -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

def QuarterBridgePair (P : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 2 * (u + v) ≤ 1 + a →
    windowMass P a u + windowMass P a v ≤ a / 2

theorem quarter_bridge_reverse {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s t : ℝ} {K : ℕ} (hP : StandingProfile U S P a)
    (ha : 0 < a) (hpair : QuarterBridgePair P a)
    (hs : (K : ℝ) * a - a ≤ s) (hs' : s ≤ (K : ℝ) * a + a)
    (ht : (K : ℝ) * a - a ≤ t) (ht' : t ≤ (K : ℝ) * a + a)
    (hbud : 2 * (s + t - K * a + a) ≤ 1 + a) :
    P s + P t ≤ K * a / 2 ∧
    (K * a / 2 ≤ P s + P t → ∀ i : ℕ, i < K →
      windowMass P a (s - i * a) + windowMass P a (t - K * a + (i + (1 : ℝ)) * a) = a / 2) := by
  let f (i : ℕ) := windowMass P a (s - i * a) +
    windowMass P a (t - ((K - 1 - i : ℕ) : ℝ) * a)
  have he (i : ℕ) (hi : i < K) : f i =
      windowMass P a (s - i * a) + windowMass P a (t - K * a + (i + (1 : ℝ)) * a) := by
    unfold f
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    congr 2
    ring
  have hb (i : ℕ) (hi : i ∈ Finset.range K) : f i ≤ a / 2 := by
    have hi' := Finset.mem_range.mp hi
    have hi₁ : (i : ℝ) + 1 ≤ K := by exact_mod_cast (Nat.succ_le_of_lt hi')
    have := mul_le_mul_of_nonneg_right hi₁ ha.le
    rw [he i hi']
    apply hpair <;> linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) ha.le]
  have hzero (x : ℝ) (h : x ≤ K * a + a) : P (x - K * a) = 0 :=
    profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (by linarith)
  have hsum : ∑ i ∈ Finset.range K, f i = P s + P t := by
    have hrev : ∑ i ∈ Finset.range K, windowMass P a (t - ((K - 1 - i : ℕ) : ℝ) * a) =
        ∑ i ∈ Finset.range K, windowMass P a (t - i * a) :=
      Finset.sum_range_reflect (fun i : ℕ => windowMass P a (t - i * a)) K
    unfold f
    rw [Finset.sum_add_distrib, hrev, T3.sum_windowMass_range, T3.sum_windowMass_range,
      hzero s hs', hzero t ht', sub_zero, sub_zero]
  constructor
  · have h := Finset.sum_le_sum hb
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    linarith
  intro h i hi
  rw [← he i hi]
  refine le_antisymm (hb i (Finset.mem_range.mpr hi)) ?_
  by_contra! hlt
  have hstrict := Finset.sum_lt_sum hb ⟨i, Finset.mem_range.mpr hi, hlt⟩
  rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hstrict
  linarith

end Erdos361.Reciprocal
