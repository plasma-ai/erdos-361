module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reversed least-period windows with tails before eleven twenty-fourths -/

@[expose] public section

open Filter
open scoped BigOperators

namespace Erdos361.Row17

/-- The proposed order-seven mass at the cutoff of Row 17. -/
noncomputable def bound (s : ℝ) : ℝ := (3 * s - 1 / 2) / 7

/-- The retained-prefix bound supplied by the dense-prefix argument. -/
noncomputable def prefixCap (t : ℝ) : ℝ := t ^ 2 / (1 + t - t ^ 2 / 4)

/-- The prefix bound required by the reverse-window argument at cutoff `s`. -/
def SparsePrefix (P : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ t, 1 / 20 ≤ t → t ≤ s → P t ≤ prefixCap t

/-- An excessive pair with a permissible doubled budget and physical tails by `11/24`. -/
def ShortReversePair (P : ℝ → ℝ) (a s : ℝ) : Prop :=
  ∃ u v : ℝ, 0 ≤ u ∧ u ≤ v ∧ v ≤ s ∧ 2 * (u + v) ≤ 1 + a ∧
    u + v - 3 * a / 2 ≤ 11 / 24 ∧ a / 2 < windowMass P a u + windowMass P a v

/-- If the reversed windows exceed the total half-pair allowance, one pair has a
strict excess and satisfies the same common budget and tail bound. -/
theorem exists_shortReversePair {P : ℝ → ℝ} {a s top : ℝ} (ha : 0 ≤ a) (htop : top ≤ s)
    (K : ℕ) (hbottom : 0 ≤ top - (K : ℝ) * a)
    (hbudget : 2 * (2 * top - ((K : ℝ) - 1) * a) ≤ 1 + a)
    (htail : 2 * top - ((K : ℝ) - 1) * a - 3 * a / 2 ≤ 11 / 24)
    (hex : P (top - (K : ℝ) * a) + (K : ℝ) * a / 4 < P top) :
    ShortReversePair P a s := by
  let t (i : Fin K) := top - (i.val : ℝ) * a
  have hsum : ∑ i : Fin K, windowMass P a (t i) = P top - P (top - (K : ℝ) * a) := by
    rw [← sum_windowMass_range P a top K, ← Fin.sum_univ_eq_sum_range]
  have hrev : ∑ i : Fin K, windowMass P a (t i.rev) = ∑ i : Fin K, windowMass P a (t i) := by
    simpa only [Fin.revPerm_apply, Function.comp_apply] using
      (Equiv.sum_comp (@Fin.revPerm K) (windowMass P a ∘ t))
  have hpair : ∃ i : Fin K, a / 2 < windowMass P a (t i) + windowMass P a (t i.rev) := by
    by_contra! h
    have hle := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
    rw [Finset.sum_add_distrib, hrev, hsum] at hle
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    linarith only [hle, hex]
  obtain ⟨i, hi⟩ := hpair
  have hiK : (i.val : ℝ) + ((Fin.rev i).val : ℝ) + 1 = (K : ℝ) := by
    exact_mod_cast (show i.val + (Fin.rev i).val + 1 = K by
      rw [Fin.val_rev]
      have := i.isLt
      omega)
  have htotal : t i + t i.rev = 2 * top - ((K : ℝ) - 1) * a := by
    dsimp only [t]
    linarith only [congrArg (fun j : ℝ => j * a) hiK]
  have ht (j : Fin K) : 0 ≤ t j ∧ t j ≤ s := by
    have hjK : (j.val : ℝ) ≤ K := Nat.cast_le.mpr j.isLt.le
    exact ⟨by dsimp [t]; linarith only [mul_le_mul_of_nonneg_right hjK ha, hbottom],
      by dsimp [t]; linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) j.val) ha, htop]⟩
  have hb : 2 * (t i + t i.rev) ≤ 1 + a := htotal ▸ hbudget
  have htail' : t i + t i.rev - 3 * a / 2 ≤ 11 / 24 := htotal ▸ htail
  rcases le_total (t i) (t i.rev) with h | h
  · exact ⟨t i, t i.rev, (ht i).1, h, (ht i.rev).2, hb, htail', hi⟩
  · refine ⟨t i.rev, t i, (ht i.rev).1, h, (ht i).2, ?_, ?_, ?_⟩
    · simpa only [add_comm] using hb
    · simpa only [add_comm] using htail'
    · simpa only [add_comm] using hi

/-- Rounding the number of removed periods to the nearest integer leaves the
retained cutoff within half a period of the chosen center. -/
private theorem exists_nearest_trim {a s A₀ : ℝ} (ha : 0 < a) (hA : A₀ ≤ s) :
    ∃ k : ℕ, A₀ - a / 2 ≤ s - (k : ℝ) * a ∧ s - (k : ℝ) * a ≤ A₀ + a / 2 := by
  let q := (s - A₀) / a + 1 / 2
  have hq : 0 ≤ q := add_nonneg (div_nonneg (sub_nonneg.mpr hA) ha.le) (by norm_num)
  have heq : q * a = s - A₀ + a / 2 := by
    dsimp [q]
    rw [add_mul, div_mul_cancel₀ _ ha.ne']
    ring
  have hlo := mul_le_mul_of_nonneg_right (Nat.floor_le hq) ha.le
  have hhi := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one q) ha
  rw [heq] at hlo
  rw [heq, add_mul, one_mul] at hhi
  exact ⟨⌊q⌋₊, by linarith, by linarith⟩

/-- On the short remainder interval, the prefix cap is bounded by its numerator. -/
private theorem prefixCap_le_sq {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 5 / 48) :
    prefixCap t ≤ t ^ 2 := by
  unfold prefixCap
  apply div_le_self (sq_nonneg t)
  nlinarith only [mul_nonneg ht₀ (show 0 ≤ 1 - t / 4 by linarith)]

/-- The nearest-integer mesh on the lower cutoff band produces a short excessive pair.
The coarse estimate `prefixCap A ≤ A^2 ≤ (5/48)*A` suffices on the whole remainder interval. -/
theorem reversePair_nearest_lower {P : ℝ → ℝ} {a s : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1 / 24)
    (hs₀ : 13 / 36 ≤ s) (hs₁ : s ≤ 3 / 8) (hprefix : SparsePrefix P s)
    (hex : bound s < P s) : ShortReversePair P a s := by
  obtain ⟨k, hlo, hhi⟩ := exists_nearest_trim (s := s) (A₀ := 1 / 12) ha (by linarith)
  let A := s - (k : ℝ) * a
  have hA₀ : 1 / 16 ≤ A := by dsimp [A]; linarith
  have hA₁ : A ≤ 5 / 48 := by dsimp [A]; linarith
  have hAs : A ≤ s := sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) ha.le)
  have hp := (hprefix A (by linarith) hAs).trans (prefixCap_le_sq (by linarith) hA₁)
  have hsq : A ^ 2 ≤ (5 / 48) * A := by
    nlinarith only [mul_le_mul_of_nonneg_right hA₁ (show 0 ≤ A by linarith)]
  have hmass : P A + (s - A) / 4 ≤ bound s := by
    unfold bound
    linarith only [hp, hsq, hA₀, hs₀]
  have hi : 2 * s - ((k : ℝ) - 1) * a = s + A + a := by dsimp [A]; ring
  change A ≤ 1 / 12 + a / 2 at hhi
  refine exists_shortReversePair ha.le le_rfl k (show 0 ≤ A by linarith only [hA₀]) ?_ ?_ ?_
  · rw [hi]
    linarith only [hhi, ha₁, hs₁]
  · rw [hi]
    linarith only [hhi, hs₁]
  · have heq : s - A = (k : ℝ) * a := by dsimp [A]; ring
    change P A + (k : ℝ) * a / 4 < P s
    rw [← heq]
    exact hmass.trans_lt hex

/-- The nearest-integer mesh on the upper cutoff band also produces a short pair.
For remainders below `1/20`, charge the prefix through `1/20` by monotonicity. -/
theorem reversePair_nearest_upper {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile l S P a) (ha : 0 < a) (ha₁ : a ≤ 1 / 24)
    (hs₀ : 3 / 8 ≤ s) (hs₁ : s ≤ 2 / 5) (hprefix : SparsePrefix P s)
    (hex : bound s < P s) : ShortReversePair P a s := by
  let A₀ := 11 / 24 - s - 1 / 1000
  obtain ⟨k, hlo, hhi⟩ := exists_nearest_trim (s := s) (A₀ := A₀) ha (by dsimp [A₀]; linarith)
  let A := s - (k : ℝ) * a
  have hA₀ : 73 / 2000 ≤ A := by dsimp [A, A₀] at hlo ⊢; linarith
  have hA₁ : A ≤ 5 / 48 := by dsimp [A, A₀] at hhi ⊢; linarith
  have hAs : A ≤ s := sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) ha.le)
  have hmass : P A + (s - A) / 4 ≤ bound s := by
    unfold bound
    by_cases hA : 1 / 20 ≤ A
    · have hp := (hprefix A hA hAs).trans (prefixCap_le_sq (by linarith) hA₁)
      have hsq : A ^ 2 ≤ (5 / 48) * A := by
        nlinarith only [mul_le_mul_of_nonneg_right hA₁ (show 0 ≤ A by linarith)]
      linarith only [hp, hsq, hA, hs₀]
    · have hmon := Shared.profile_monotone hP.toIsProfile (le_of_lt (lt_of_not_ge hA))
      have hp := (hmon.trans (hprefix (1 / 20) le_rfl (by linarith))).trans
        (prefixCap_le_sq (by norm_num) (by norm_num))
      linarith only [hp, hA₀, hs₀]
  have hi : 2 * s - ((k : ℝ) - 1) * a = s + A + a := by dsimp [A]; ring
  change A ≤ A₀ + a / 2 at hhi
  refine exists_shortReversePair ha.le le_rfl k (show 0 ≤ A by linarith only [hA₀]) ?_ ?_ ?_
  · rw [hi]
    dsimp [A₀] at hhi
    linarith only [hhi, ha₁]
  · rw [hi]
    dsimp [A₀] at hhi
    linarith only [hhi]
  · have heq : s - A = (k : ℝ) * a := by dsimp [A]; ring
    change P A + (k : ℝ) * a / 4 < P s
    rw [← heq]
    exact hmass.trans_lt hex

/-- Closed minimum slabs for the five shifted window counts. -/
private def ShiftedCount (s a : ℝ) (k : ℕ) : Prop :=
  (k = 7 ∧ a ≤ 4 * bound s / 7) ∨
  (k = 6 ∧ 4 * bound s / 7 ≤ a ∧ a ≤ 2 * bound s / 3) ∨
  (k = 5 ∧ 2 * bound s / 3 ≤ a ∧ a ≤ 4 * bound s / 5) ∨
  (k = 4 ∧ 4 * bound s / 5 ≤ a ∧ a ≤ bound s) ∨
  (k = 3 ∧ bound s ≤ a)

/-- The common trimmed mesh uses a linear charge for the retained prefix. When
physical width does not suffice, the retained cutoff is at least `1/20` and
its prefix cap is bounded by `(5/48)*A`. -/
private theorem shifted_geometry {s a : ℝ} {k : ℕ}
    (hs₀ : 13 / 36 ≤ s) (hs₁ : s ≤ 2 / 5) (ha₀ : 1 / 24 ≤ a) (ha₁ : a ≤ 1 / 10)
    (hk : ShiftedCount s a k) :
    let t := min s (1 / 4 + (2 * (k : ℝ) - 1) * a / 4)
    let A := t - (k : ℝ) * a
    let q := bound s - (s - t) - (k : ℝ) * a / 4
    0 ≤ A ∧ A ≤ 5 / 48 ∧ (A ≤ a → 0 ≤ q) ∧
      (a < A → A - a ≤ q ∨ (1 / 20 ≤ A ∧ (5 / 48) * A ≤ q)) := by
  dsimp only [ShiftedCount, bound] at hk
  dsimp only [bound]
  rcases hk with ⟨rfl, hk₁⟩ | ⟨rfl, hk₀, hk₁⟩ | ⟨rfl, hk₀, hk₁⟩ |
    ⟨rfl, hk₀, hk₁⟩ | ⟨rfl, hk₀⟩
  all_goals
    norm_num only [Nat.cast_ofNat]
    rw [min_def]
    split_ifs with ht
    all_goals
      try push Not at ht
      norm_num only at ht
      refine ⟨by linarith, by linarith, fun h => by linarith, fun h => ?_⟩
      first
      | exact Or.inl (by linarith)
      | right; constructor <;> linarith
      | apply or_iff_not_imp_left.mpr
        intro hwidth
        push Not at hwidth
        constructor <;> linarith

/-- The shifted mesh works across both cutoff bands with one common trim and
produces the same physical tail cutoff as the nearest-integer mesh. -/
theorem reversePair_shifted {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile l S P a)
    (ha₀ : 1 / 24 ≤ a) (ha₁ : a ≤ 1 / 10) (hs₀ : 13 / 36 ≤ s) (hs₁ : s ≤ 2 / 5)
    (hprefix : SparsePrefix P s) (hex : bound s < P s) : ShortReversePair P a s := by
  have hk : ∃ k, ShiftedCount s a k := by
    by_cases h₇ : a ≤ 4 * bound s / 7
    · exact ⟨7, .inl ⟨rfl, h₇⟩⟩
    by_cases h₆ : a ≤ 2 * bound s / 3
    · exact ⟨6, .inr (.inl ⟨rfl, le_of_not_ge h₇, h₆⟩)⟩
    by_cases h₅ : a ≤ 4 * bound s / 5
    · exact ⟨5, .inr (.inr (.inl ⟨rfl, le_of_not_ge h₆, h₅⟩))⟩
    by_cases h₄ : a ≤ bound s
    · exact ⟨4, .inr (.inr (.inr (.inl ⟨rfl, le_of_not_ge h₅, h₄⟩)))⟩
    exact ⟨3, .inr (.inr (.inr (.inr ⟨rfl, le_of_not_ge h₄⟩)))⟩
  obtain ⟨k, hk⟩ := hk
  let t := min s (1 / 4 + (2 * (k : ℝ) - 1) * a / 4)
  let A := t - (k : ℝ) * a
  let q := bound s - (s - t) - (k : ℝ) * a / 4
  obtain ⟨hA₀, hA₁, hemp, hcharge⟩ := shifted_geometry hs₀ hs₁ ha₀ ha₁ hk
  have ht : t ≤ s := min_le_left _ _
  have hwidth : P A ≤ q := by
    by_cases hAa : A ≤ a
    · rw [Shared.profileZeroBelowScale l S P a hP.toIsProfile hP.scale A hAa]
      exact hemp hAa
    rcases hcharge (lt_of_not_ge hAa) with h | ⟨h₀, h₁⟩
    · have haA := le_of_not_ge hAa
      have hp := Shared.profile_sub_le hP.toIsProfile haA
      rw [Shared.profileZeroBelowScale l S P a hP.toIsProfile hP.scale a le_rfl, sub_zero] at hp
      exact hp.trans h
    · have hAs : A ≤ s := (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (by linarith))).trans ht
      have hp := (hprefix A h₀ hAs).trans (prefixCap_le_sq hA₀ hA₁)
      exact hp.trans ((by
        nlinarith only [mul_le_mul_of_nonneg_right hA₁ hA₀] : A ^ 2 ≤ (5 / 48) * A).trans h₁)
  have hbudget : 2 * (2 * t - ((k : ℝ) - 1) * a) ≤ 1 + a := by
    linarith only [show t ≤ 1 / 4 + (2 * (k : ℝ) - 1) * a / 4 from min_le_right _ _]
  have htail : 2 * t - ((k : ℝ) - 1) * a - 3 * a / 2 ≤ 11 / 24 := by
    linarith only [hbudget, ha₀]
  have hmono := Shared.profile_sub_le hP.toIsProfile ht
  exact exists_shortReversePair (by linarith) ht k hA₀ hbudget htail (by
    change P A + (k : ℝ) * a / 4 < P t
    change P A ≤ bound s - (s - t) - (k : ℝ) * a / 4 at hwidth
    linarith only [hwidth, hmono, hex])

end Erdos361.Row17
