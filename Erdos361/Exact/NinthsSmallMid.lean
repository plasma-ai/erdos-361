module

public import Erdos361.Exact.NinthsPeriod
import Erdos361.UpperBound.Rows.T3.Hull
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Reversed windows from one eighteenth to two twenty-firsts -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Reverse the two rows at a period above the minimum. From one eighteenth
onwards the pair budget alone ensures that the cap applies. -/
private theorem ninths_paired (D : NinthsData U S P a) (hc : NinthsCap U S P)
    {y : ℕ → ℕ} {b u v : ℝ} (hy : IsActualPeriod U S y b) (hb : 1 / 18 ≤ b)
    (k : ℕ) (hu : u ≤ 4 / 9) (hv : v ≤ 4 / 9)
    (hu₀ : u ≤ k * b + a) (hv₀ : v ≤ k * b + a)
    (hbudget : 2 * (u + v) ≤ 1 + (2 * k - 1) * b) :
    P u + P v ≤ k * b / 2 := by
  have hcap : WindowPairCap P b :=
    fun s t hs ht h => hc hy s t hs ht h (by linarith)
  have hpair (i : ℕ) (hi : i < k) :
      windowMass P b (u - i * b) + windowMass P b (v - ((k - 1 - i : ℕ) : ℝ) * b) ≤ b / 2 := by
    apply windowPairCap_signed D.hP.toIsProfile hy.pos.le hcap
    · linarith [mul_nonneg (Nat.cast_nonneg i) hy.pos.le]
    · linarith [mul_nonneg (Nat.cast_nonneg (k - 1 - i)) hy.pos.le]
    · linarith [T3.reversePair_sum (a := b) (c := u) hi]
  have hrev := Finset.sum_range_reflect (fun i : ℕ => windowMass P b (v - i * b)) k
  have hle := Finset.sum_le_sum fun i hi => hpair i (Finset.mem_range.mp hi)
  have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
  rw [Finset.sum_add_distrib, hrev, sum_windowMass_range, sum_windowMass_range,
    hz (u - k * b) (by linarith), hz (v - k * b) (by linarith),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  linarith

/-- Trim the same width from each row and pay for the omitted interval
using the unit Lipschitz bound. -/
private theorem ninths_width (D : NinthsData U S P a) (hc : NinthsCap U S P)
    (ha : 1 / 18 ≤ a) {y : ℕ → ℕ} {b : ℝ} (hy : IsActualPeriod U S y b)
    (hb : a < b) (k : ℕ) (hz : 4 / 9 ≤ k * b + a) (hk : k * b / 4 < 1 / 9)
    (hw : 4 / 9 - 1 / 4 - (k - 1) * b / 4 < 1 / 9) : False := by
  let t := min (4 / 9) ((1 + (2 * k - 1) * b) / 4)
  have ht : t ≤ 4 / 9 := min_le_left _ _
  have hbudget : t ≤ (1 + (2 * k - 1) * b) / 4 := min_le_right _ _
  have h := ninths_paired D hc hy (ha.trans hb.le) k ht ht (ht.trans hz) (ht.trans hz)
    (by linarith)
  have hl : 4 / 9 + k * b / 4 - 1 / 9 < t := lt_min (by linarith) (by linarith)
  linarith [D.hm, profile_sub_le D.hP.toIsProfile ht]

/-- Keep one row at four ninths and reflect the uncovered part of the other
about the midpoint of the omitted target after subtracting two periods. -/
private theorem ninths_staggered (D : NinthsData U S P a) (hc : NinthsCap U S P)
    (ha : 1 / 18 ≤ a) {y : ℕ → ℕ} {b : ℝ} (hy : IsActualPeriod U S y b)
    (hb : a < b) (k : ℕ) (hz : 4 / 9 ≤ k * b + a)
    (hv : 1 / 2 + (k - 1 / 2) * b - 4 / 9 ≤ 4 / 9)
    (hr : k * b / 2 + b - 1 / 18 < 2 / 9) : False := by
  have h := ninths_paired D hc hy (ha.trans hb.le) k le_rfl hv hz (hv.trans hz) (by linarith)
  have hh := T3.hull_le D.hP hy.mem hy.tendsto 2 2 (by decide) hv
    (by push_cast; linarith [mul_nonneg (Nat.cast_nonneg k) hy.pos.le])
  push_cast at hh
  have hlt := lt_of_le_of_lt hh (show _ < 2 / 9 - k * b / 2 from
    max_lt (by linarith only [hz, hb]) (by linarith only [hr]))
  linarith [D.hm]

/-- Reflect the uncovered interval after trimming both rows equally. -/
private theorem ninths_reflected (D : NinthsData U S P a) (hc : NinthsCap U S P)
    (ha : 1 / 18 ≤ a) {y : ℕ → ℕ} {b : ℝ} (hy : IsActualPeriod U S y b)
    (hb : a < b) (k : ℕ) (ht : (1 + (2 * k - 1) * b) / 4 ≤ 4 / 9)
    (hz : (1 + (2 * k - 1) * b) / 4 ≤ k * b + a)
    (hl : k * b / 4 + (1 - 2 * b) / 2 - (1 + (2 * k - 1) * b) / 4 < 1 / 9)
    (hr : k * b / 4 + 4 / 9 - (1 - 2 * b) / 2 < 1 / 9) : False := by
  have h := ninths_paired D hc hy (ha.trans hb.le) k ht ht hz hz (by linarith)
  have hh := T3.hull_le D.hP hy.mem hy.tendsto 2 2 (by decide) ht
    (by push_cast; linarith [mul_nonneg (Nat.cast_nonneg k) hy.pos.le])
  push_cast at hh
  have hlt := lt_of_le_of_lt hh (show _ < 1 / 9 - k * b / 4 from
    max_lt (by linarith only [hl]) (by linarith only [hr]))
  linarith [D.hm]

/-- For each minimum choose a slightly larger period in the same interval.
This makes the bound strict even at the lower endpoints. -/
theorem ninths_small_mid (D : NinthsData U S P a) (hc : NinthsCap U S P)
    (hp : ∀ t : ℝ, a < t → 0 < P t) (ha : 1 / 18 ≤ a) (hu : a < 2 / 21) : False := by
  rcases lt_or_ge a (4 / 63) with h₁ | h₁
  · obtain ⟨y, b, hb, ht, hy⟩ := ninths_period D hp h₁
    apply ninths_width D hc ha hy hb 7 <;> push_cast <;> linarith only [ha, hb, ht]
  rcases lt_or_ge a (1 / 15) with h₂ | h₂
  · obtain ⟨y, b, hb, ht, hy⟩ := ninths_period D hp h₂
    apply ninths_staggered D hc ha hy hb 6 <;> push_cast <;> linarith only [h₁, hb, ht]
  rcases lt_or_ge a (2 / 27) with h₃ | h₃
  · obtain ⟨y, b, hb, ht, hy⟩ := ninths_period D hp h₃
    apply ninths_width D hc ha hy hb 6 <;> push_cast <;> linarith only [h₂, hb, ht]
  rcases lt_or_ge a (5 / 63) with h₄ | h₄
  · obtain ⟨y, b, hb, ht, hy⟩ := ninths_period D hp h₄
    apply ninths_staggered D hc ha hy hb 5 <;> push_cast <;> linarith only [h₃, hb, ht]
  rcases lt_or_ge a (1 / 12) with h₅ | h₅
  · obtain ⟨y, b, hb, ht, hy⟩ := ninths_period D hp h₅
    apply ninths_reflected D hc ha hy hb 4 <;> push_cast <;> linarith only [h₄, hb, ht]
  rcases lt_or_ge a (4 / 45) with h₆ | h₆
  · obtain ⟨y, b, hb, ht, hy⟩ := ninths_period D hp h₆
    apply ninths_width D hc ha hy hb 5 <;> push_cast <;> linarith only [h₅, hb, ht]
  rcases lt_or_ge a (5 / 54) with h₇ | h₇
  · obtain ⟨y, b, hb, ht, hy⟩ := ninths_period D hp h₇
    apply ninths_staggered D hc ha hy hb 4 <;> push_cast <;> linarith only [h₆, hb, ht]
  obtain ⟨y, b, hb, ht, hy⟩ := ninths_period D hp hu
  apply ninths_reflected D hc ha hy hb 3 <;> push_cast <;> linarith only [h₇, hb, ht]

end Erdos361.Reciprocal
