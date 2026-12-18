module

public import Erdos361.Exact.EighthJoinSmallTypes
import Erdos361.UpperBound.Anchors.A1.TwoGrowth
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row4.LargeTripleStepOneRows
import Erdos361.UpperBound.Rows.Row6.O1Growth
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The short step-one donor of Lev parameter three at 23/60 -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Keep both minimum terms until the limit, to include equality
between the width and three times the prefix mass. -/
private theorem eighth_join_small_three_growth (D : EighthJoinData U S P a)
    (X : EighthJoinSmallDonor U S P a 3) (hp : 0 < P (23 / 60 - 2 * a)) :
    6 * P (23 / 60 - 2 * a) ≤ P (3 * X.b) - P (3 * a) := by
  let A (n : ℕ) := prefixMembers (S n) ⌊(23 / 60 - 2 * a) * n⌋₊
  have hA : Tendsto (fun n => ((A n).card : ℝ) / n) U (𝓝 (P (23 / 60 - 2 * a))) :=
    D.hP.tendsto _
  have hcard := eventually_block_large D.hP.le_atTop hA hp X.hspan
  have hev : ∀ᶠ n in U, (∀ z ∈ A n, z ∈ S n) ∧ leastPositive (S n) ∈ A n ∧
      A n ⊆ Finset.Icc (leastPositive (S n)) (X.y n) :=
    X.hev.mono fun _ hn => ⟨fun _ hz => (mem_prefixMembers.mp hz).2, hn.2.2⟩
  have h₂ := hA.add (X.hspan.min (hA.const_mul 2))
  have h₃ := h₂.add (X.hspan.min (hA.const_mul 3))
  have hg := Row6.o1_growth_of_card_lower D.hP le_rfl X.hlim hev 3 h₃ (e := 8) (by
    filter_upwards [X.hev, hcard] with n ⟨hy, hd, hx, hsub⟩ hn
    have hg := A1.card_nsmul_add_min_le_cast hx hy hsub hd hn.2.1 1 2 rfl
    have hg' := A1.card_nsmul_add_min_le_cast hx hy hsub hd hn.2.1 2 3 rfl
    rw [one_nsmul] at hg
    norm_num at hg hg'
    rw [← mul_div_assoc, min_div_div_right (Nat.cast_nonneg n), ← add_div,
      ← mul_div_assoc, min_div_div_right (Nat.cast_nonneg n), ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hg, hg']) (Nat.cast_nonneg _))
  have hw := X.hw
  push_cast at hw hg
  rw [min_eq_right (show 2 * P (23 / 60 - 2 * a) ≤ X.b - a by linarith),
    min_eq_right hw] at hg
  linarith only [hg]

/-- The seventh sum interval must end by the target. Pairing the
terminal window with its complement then leaves too little room
for the triple sum and the reflection of the fivefold sum. -/
theorem eighth_join_small_three (D : EighthJoinData U S P a)
    (hl : 1 / 12 ≤ a) (hu : a < 1 / 10) (hc : LongThirdCap U S P)
    (X : EighthJoinSmallDonor U S P a 3) : False := by
  have hp : 0 < P (23 / 60 - 2 * a) := by linarith [X.hp]
  have h₃ := eighth_join_small_three_growth D X hp
  have h₅ := Row4.profile_sub_le_of_stepOne_reflection_affine D.hP hp X.hlim X.hspan X.hev
    (by decide : 3 ≤ 5) X.hw X.hw' le_rfl le_rfl
  have hw := X.hw
  have hw' := X.hw'
  norm_num at h₅ hw hw'
  have h₇ : 6 * a + X.b + 12 * P (23 / 60 - 2 * a) ≤ 1 := by
    by_contra! h
    have hh := X.hfill 7 (by decide) 1 1
      (by norm_num; linarith only [hl, hw', X.hb]) (by norm_num; linarith only [h])
    obtain ⟨n, hn, hmiss⟩ := (hh.and D.hP.omits).exists
    exact hmiss (hn n (by simp) (by simp))
  let t := (1 + a) / 2 - 23 / 60
  have hcap := hc (leastPositive_actualPeriod D.hP (by linarith))
  have hpair := hcap (23 / 60) t (by norm_num) (by unfold t; linarith) (by unfold t; linarith)
  unfold windowMass at hpair
  rw [D.hm, profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
    _ (show t - a ≤ a by unfold t; linarith)] at hpair
  have h₁ := profile_sub_le_max D.hP.toIsProfile (3 * a) (23 / 60 - a)
  have h₂ := profile_sub_le_max D.hP.toIsProfile (1 - 5 * a) (3 * X.b)
  have h₄ := profile_sub_le_max D.hP.toIsProfile t (1 - 5 * X.b)
  unfold t at hpair h₄
  rcases le_max_iff.mp h₁ with h₁ | h₁ <;>
    rcases le_max_iff.mp h₂ with h₂ | h₂ <;>
    rcases le_max_iff.mp h₄ with h₄ | h₄ <;>
    linarith only [hl, hu, X.hp, X.hb, hw, hw', h₇, h₅, h₃, hpair, h₁, h₂, h₄]

end Erdos361.Reciprocal
