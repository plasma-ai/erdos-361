module

public import Erdos361.Exact.SevenRightData
public import Erdos361.UpperBound.Rows.Row17.Reverse
import all Erdos361.UpperBound.Rows.Row17.Reverse
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Reversed windows at equality on the order-seven ramp -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row17 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- A strict linear upper bound even at the largest retained cutoff. -/
private theorem seven_right_linear (hs : SparsePrefix P s) {A : ℝ}
    (hl : 1 / 20 ≤ A) (hu : A ≤ 5 / 48) (ht : A ≤ s) : P A < 5 / 48 * A := by
  have hA : 0 < A := by linarith
  have hden : 1 < 1 + A - A ^ 2 / 4 := by
    nlinarith only [mul_pos hA (show 0 < 1 - A / 4 by linarith)]
  refine (hs A hl ht).trans_lt ?_
  unfold prefixCap
  refine (div_lt_self (pow_pos hA 2) hden).trans_le ?_
  nlinarith only [mul_le_mul_of_nonneg_right hu hA.le]

/-- Round to the nearest number of periods leaving a prefix centered
at the smaller of 1/12 and 11/24 minus the cutoff. -/
private theorem seven_right_nearest (D : SevenRightData U S P a s) (hs : SparsePrefix P s)
    (ha : 0 < a) (hu : a ≤ 1 / 24) : ShortReversePair P a s := by
  have h₀ := D.hl
  have h₁ := D.hu
  let c := min (1 / 12) (11 / 24 - s)
  have hc : 7 / 120 ≤ c := le_min (by norm_num) (by linarith)
  have hc₁ : c ≤ 1 / 12 := min_le_left _ _
  have hc₂ : c ≤ 11 / 24 - s := min_le_right _ _
  obtain ⟨k, hlo, hhi⟩ := exists_nearest_trim ha (show c ≤ s by linarith)
  let A := s - k * a
  have hl : 3 / 80 ≤ A := by dsimp [A]; linarith
  have hh : A ≤ 5 / 48 := by dsimp [A]; linarith
  have hm : P A < (3 * s - 1 / 2) / 7 - (s - A) / 4 := by
    rcases le_total (1 / 20) A with h | h
    · linarith [seven_right_linear hs h hh (by linarith)]
    have hcap := (profile_monotone D.hP.toIsProfile h).trans (hs (1 / 20) le_rfl (by linarith))
    norm_num [prefixCap] at hcap
    linarith
  refine exists_shortReversePair ha.le le_rfl k (show 0 ≤ A by linarith)
    (by linarith) (by linarith) ?_
  dsimp [A] at hm
  linarith [D.hm]

/-- Choose the largest count up to seven whose untrimmed windows
cost strictly less than the target mass. If the minimum alone does
not leave a strict gap, use the linear prefix bound. -/
private theorem seven_right_windows (hl : 13 / 36 ≤ s) (hu : s < 2 / 5)
    (ha : 1 / 24 ≤ a) (hb : a ≤ 1 / 10) :
    ∃ k : ℕ,
      let t := min s (1 / 4 + (2 * k - 1) * a / 4)
      let A := t - k * a
      let q := bound s - (s - t) - k * a / 4
      0 ≤ A ∧ A ≤ 5 / 48 ∧ 0 < q ∧ (q ≤ A - a → 1 / 20 ≤ A ∧ 5 / 48 * A ≤ q) := by
  have hk : ∃ k : ℕ,
      (k = 7 ∧ a < 4 * bound s / 7) ∨
      (k = 6 ∧ 4 * bound s / 7 ≤ a ∧ a < 2 * bound s / 3) ∨
      (k = 5 ∧ 2 * bound s / 3 ≤ a ∧ a < 4 * bound s / 5) ∨
      (k = 4 ∧ 4 * bound s / 5 ≤ a ∧ a < bound s) ∨
      (k = 3 ∧ bound s ≤ a) := by
    rcases lt_or_ge a (4 * bound s / 7) with h₇ | h₇
    · exact ⟨7, .inl ⟨rfl, h₇⟩⟩
    rcases lt_or_ge a (2 * bound s / 3) with h₆ | h₆
    · exact ⟨6, .inr (.inl ⟨rfl, h₇, h₆⟩)⟩
    rcases lt_or_ge a (4 * bound s / 5) with h₅ | h₅
    · exact ⟨5, .inr (.inr (.inl ⟨rfl, h₆, h₅⟩))⟩
    rcases lt_or_ge a (bound s) with h₄ | h₄
    · exact ⟨4, .inr (.inr (.inr (.inl ⟨rfl, h₅, h₄⟩)))⟩
    exact ⟨3, .inr (.inr (.inr (.inr ⟨rfl, h₄⟩)))⟩
  obtain ⟨k, hk⟩ := hk
  refine ⟨k, ?_⟩
  unfold bound at hk ⊢
  rcases hk with ⟨rfl, h₇⟩ | ⟨rfl, h₇, h₆⟩ | ⟨rfl, h₆, h₅⟩ | ⟨rfl, h₅, h₄⟩ | ⟨rfl, h₄⟩
  all_goals
    norm_num only [Nat.cast_ofNat]
    rw [min_def]
    split_ifs <;> refine ⟨?_, ?_, ?_, fun h => ⟨?_, ?_⟩⟩ <;> linarith

/-- Sparse prefixes force a strict excess in some reversed pair.
Both the doubled budget and the tail cutoff hold at that pair. -/
theorem seven_right_reverse (D : SevenRightData U S P a s) (hs : SparsePrefix P s)
    (ha : 0 < a) (hu : a ≤ 1 / 10) : ShortReversePair P a s := by
  rcases le_or_gt a (1 / 24) with h | h
  · exact seven_right_nearest D hs ha h
  obtain ⟨k, hA, hA', hq, hcharge⟩ := seven_right_windows D.hl D.hu h.le hu
  let t := min s (1 / 4 + (2 * k - 1) * a / 4)
  let A := t - k * a
  let q := bound s - (s - t) - k * a / 4
  have ht : t ≤ s := min_le_left _ _
  have hp : P A < q := by
    rcases le_or_gt A a with he | he
    · rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale A he]
      exact hq
    rcases lt_or_ge (A - a) q with hw | hw
    · have hsub := profile_sub_le D.hP.toIsProfile he.le
      rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale a le_rfl, sub_zero] at hsub
      exact hsub.trans_lt hw
    obtain ⟨hl, hm⟩ := hcharge hw
    exact (seven_right_linear hs hl hA' ((sub_le_self _ (mul_nonneg
      (Nat.cast_nonneg k) ha.le)).trans ht)).trans_le hm
  have hb : 2 * (2 * t - ((k : ℝ) - 1) * a) ≤ 1 + a := by
    linarith only [show t ≤ 1 / 4 + (2 * k - 1) * a / 4 from min_le_right _ _]
  refine exists_shortReversePair ha.le ht k hA hb (by linarith) ?_
  dsimp only [A, q, bound] at hp
  linarith [profile_sub_le D.hP.toIsProfile ht, D.hm]

end Erdos361.Reciprocal
