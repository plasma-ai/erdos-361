module

public import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Anchors.A1.TwoGrowth
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row6.O1Growth
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Donor sums at the switch to the rise

For a prefix of step one with second or third Lev parameter, its
double and triple sums need more sites than reflection permits in
their union and intersection.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared

/-- Reflect the two profile intervals together and then their overlap.
Working in the limit permits equality at both reflection boundaries. -/
theorem eighth_join_large_donor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s t b : ℝ} {y : ℕ → ℕ} {ρ : ZMod 1} {j : ℕ}
    (hP : StandingProfile U S P a) (ht : t = min s ((1 + a) / 3) - a)
    (hs : s = 23 / 60) (ha : 2 / 15 ≤ a) (ha' : a ≤ 13 / 80) (hp : 7 / 240 ≤ P t)
    (hpa : 1 / 6 ≤ a + P t) (hmin : 1 / 12 - max (s - 1 / 3) (a / 3) ≤ P t)
    (hb : b ≤ t) (hj : 2 ≤ j) (hj' : j ≤ 3)
    (hlo : (j : ℝ) * P t ≤ b - a) (hhi : b - a ≤ ((j : ℝ) + 1) * P t)
    (h6 : 1 ≤ 6 * a + 2 * j * (b - a) - j * (j + 1) * P t)
    (hlim : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b))
    (hblock : ∀ᶠ n in U, y n ∈ prefixMembers (S n) ⌊t * n⌋₊ ∧
      (leastPositive (S n) : ZMod 1) = ρ ∧
      differenceStep (prefixMembers (S n) ⌊t * n⌋₊) (leastPositive (S n)) = 1 ∧
      leastPositive (S n) ∈ prefixMembers (S n) ⌊t * n⌋₊ ∧
      prefixMembers (S n) ⌊t * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n)) : False := by
  have hgate : 2 * P t ≤ b - a ∧ 1 ≤ 4 * a + 2 * b ∧ 1 ≤ a + 4 * b := by
    interval_cases j <;> norm_num at hlo hhi h6 <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
  have h3b : 3 * b ≤ 1 - 2 * a := by linarith [min_le_right s ((1 + a) / 3)]
  let X (n : ℕ) := prefixMembers (S n) ⌊t * n⌋₊
  let x (n : ℕ) := leastPositive (S n)
  have hX : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P t)) := hP.tendsto t
  have hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a) := hP.scale
  have hwidth : Tendsto (fun n => ((y n - x n : ℕ) : ℝ) / n) U (𝓝 (b - a)) := by
    refine (hlim.sub hx).congr' ?_
    filter_upwards [hblock] with n ⟨_, _, _, hx', hsub⟩
    rw [Nat.cast_sub (Finset.mem_Icc.mp (hsub hx')).2, sub_div]
  have hcard := eventually_block_large hP.le_atTop hX (by linarith) hwidth
  have hev : ∀ᶠ n in U, (∀ z ∈ X n, z ∈ S n) ∧ x n ∈ X n ∧ X n ⊆ Finset.Icc (x n) (y n) :=
    hblock.mono fun _ hn => ⟨fun _ hz => (mem_prefixMembers.mp hz).2, hn.2.2.2⟩
  have h₂ := hX.add (hwidth.min (hX.const_mul 2))
  have h₃ := h₂.add (hwidth.min (hX.const_mul 3))
  have hg₂ := Row6.o1_growth_of_card_lower hP le_rfl hlim hev 2 h₂ (e := 3) (by
    filter_upwards [hblock, hcard] with n ⟨hy, _, hd, hx', hsub⟩ hn
    have hg := A1.card_nsmul_add_min_le_cast hx' hy hsub hd hn.2.1 1 2 rfl
    rw [one_nsmul] at hg
    norm_num at hg
    rw [← mul_div_assoc, min_div_div_right (Nat.cast_nonneg n), ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hg (Nat.cast_nonneg _))
  have hg₃ := Row6.o1_growth_of_card_lower hP le_rfl hlim hev 3 h₃ (e := 8) (by
    filter_upwards [hblock, hcard] with n ⟨hy, _, hd, hx', hsub⟩ hn
    have hg := A1.card_nsmul_add_min_le_cast hx' hy hsub hd hn.2.1 1 2 rfl
    have hg' := A1.card_nsmul_add_min_le_cast hx' hy hsub hd hn.2.1 2 3 rfl
    rw [one_nsmul] at hg
    norm_num at hg hg'
    rw [← mul_div_assoc, min_div_div_right (Nat.cast_nonneg n), ← add_div,
      ← mul_div_assoc, min_div_div_right (Nat.cast_nonneg n), ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hg, hg']) (Nat.cast_nonneg _))
  push_cast at hg₂ hg₃
  rw [min_eq_right hgate.1] at hg₂ hg₃
  have hr := reflectedShell_minimum hP (by linarith) 0
    (by linarith : 0 ≤ 2 * a) (show 2 * a ≤ 3 * b by linarith [hgate.1])
  push_cast at hr
  have hover : P (2 * b) - P (3 * a) ≤ 2 * b - (1 - a) / 2 := by
    rcases le_total (3 * a) (2 * b) with h | h
    · have h' := reflectedShell_minimum hP (by linarith) 1 (by linarith) h
      push_cast at h'
      rcases le_max_iff.mp h' with h' | h' <;> linarith [hgate.2.1]
    · linarith [profile_monotone hP.toIsProfile h, hgate.2.2]
  have hsum : 6 * P t + min (b - a) (3 * P t) ≤ 2 * (b - a) + a / 2 := by
    rcases le_max_iff.mp hr with h | h <;> linarith
  rcases max_choice (s - 1 / 3) (a / 3) with h | h <;> rw [h] at hmin <;>
    rcases min_choice (b - a) (3 * P t) with h' | h' <;> rw [h'] at hsum <;>
    linarith only [hmin, hsum, h3b, hs, ha, ha']

end Erdos361.Reciprocal
