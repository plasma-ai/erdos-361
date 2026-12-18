module

public import Erdos361.Exact.LongThirdSmallReverse
public import Erdos361.UpperBound.Rows.Row17.Reverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Minimum scales below one twelfth at three eighths -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- For at least five windows the chord of the square function
on [3/56, 11/100] lies strictly below the required prefix mass
whenever the prefix reaches beyond the minimum. -/
private theorem long_third_windows (ha : 0 < a) (hu : a < 1 / 15) :
    ∃ (k : ℕ) (t : ℝ),
      let A := t - k * a
      let q := 1 / 12 - (3 / 8 - t) - k * a / 4
      t ≤ 3 / 8 ∧ t + A + a / 2 ≤ 1 / 2 ∧ 0 < q ∧
        (a < A → 3 / 56 ≤ A ∧ A ≤ 11 / 100 ∧
          (3 / 56 + 11 / 100) * A - 3 / 56 * (11 / 100) < q) := by
  rcases le_or_gt a (1 / 24) with h | h
  · -- Round to the nearest number of periods leaving a prefix of length 1/12.
    let k := ⌊(7 / 24 + a / 2) / a⌋₊
    have hl : k * a ≤ 7 / 24 + a / 2 :=
      (le_div_iff₀ ha).mp (Nat.floor_le (by positivity))
    have hh : 7 / 24 + a / 2 < (k + 1) * a :=
      (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
    refine ⟨k, 3 / 8, le_rfl, ?_, ?_, fun _ => ⟨?_, ?_, ?_⟩⟩ <;> linarith
  have hk : ∃ k : ℕ, (k = 7 ∧ a ≤ 11 / 250) ∨
      (k = 6 ∧ 11 / 250 ≤ a ∧ a ≤ 27 / 500) ∨ (k = 5 ∧ 27 / 500 ≤ a) := by
    rcases le_total a (11 / 250) with h₇ | h₇
    · exact ⟨7, .inl ⟨rfl, h₇⟩⟩
    rcases le_total a (27 / 500) with h₆ | h₆
    · exact ⟨6, .inr (.inl ⟨rfl, h₇, h₆⟩)⟩
    exact ⟨5, .inr (.inr ⟨rfl, h₆⟩)⟩
  obtain ⟨k, hk⟩ := hk
  refine ⟨k, min (3 / 8) (1 / 4 + (2 * k - 1) * a / 4), min_le_left _ _, ?_⟩
  rcases hk with ⟨rfl, h₇⟩ | ⟨rfl, h₇, h₆⟩ | ⟨rfl, h₆⟩
  all_goals
    norm_num only [Nat.cast_ofNat]
    rw [min_def]
    split_ifs <;> refine ⟨?_, ?_, fun hA => ⟨?_, ?_, ?_⟩⟩ <;> linarith

/-- With four windows the residual prefix lies inside the first
period above the minimum. Nine copies fit under the projection budget. -/
private theorem long_third_four (D : LongThirdData U S P a s)
    (hl : 1 / 15 ≤ a) (hu : a < 1 / 12) (hc : WindowPairCap P a) : False := by
  let t := min (3 / 8) (1 / 4 + 7 * a / 4)
  have ht : t ≤ 3 / 8 := min_le_left _ _
  have ht' : t ≤ 1 / 4 + 7 * a / 4 := min_le_right _ _
  have hq := long_third_reverse D hc D.ha.le 4 ht (by norm_num; linarith)
  norm_num at hq
  have hA : a < t - 4 * a := by
    by_contra! h
    rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale _ h] at hq
    unfold t at hq
    rw [min_def] at hq
    split_ifs at hq <;> linarith
  have h60 := D.hS.mono fun _ hn => And.intro ((by decide : 60 ∣ 420).trans hn.1) hn.2
  have hw := A10.projectedPower_window D.hP h60 D.ha (t := t - 4 * a)
    (by linarith) (by decide) (by norm_num; linarith) long_third_nine
  have hb : t - 4 * a - a ≤ a := by linarith
  rw [windowMass, profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale _ hb,
    sub_zero, max_eq_right (sub_nonneg.mpr hA.le), min_eq_right hb, Nat.cast_ofNat] at hw
  have h₁ : a / 9 < 1 / 12 - (3 / 8 - t) - a := by
    unfold t
    rw [min_def]
    split_ifs <;> linarith
  have h₂ : 2 / 11 * (t - 4 * a - a) < 1 / 12 - (3 / 8 - t) - a := by
    unfold t
    rw [min_def]
    split_ifs <;> linarith
  rcases le_max_iff.mp hw with h | h
  · linarith [(le_min_iff.mp h).1]
  · linarith

/-- Below one twelfth either the sparse prefix estimate or the
ninefold projection contradicts the reversed-window lower bound. -/
theorem long_third_small (D : LongThirdData U S P a s) (ha : a < 1 / 12)
    (hc : WindowPairCap P a) (hp : Row17.SparsePrefix P (2 / 5)) : False := by
  rcases lt_or_ge a (1 / 15) with h | h
  · obtain ⟨k, t, ht, hb, hq, hchord⟩ := long_third_windows D.ha h
    have hw := long_third_reverse D hc D.ha.le k ht hb
    let A := t - k * a
    rcases le_or_gt A a with hA | hA
    · rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale A hA] at hw
      linarith
    obtain ⟨hl, hu, hlt⟩ := hchord hA
    have hcap : Row17.prefixCap A ≤ A ^ 2 := by
      unfold Row17.prefixCap
      apply div_le_self (sq_nonneg _)
      nlinarith only [mul_nonneg (show 0 ≤ A by linarith) (show 0 ≤ 1 - A / 4 by linarith)]
    have hs := (hp A (by linarith) (by linarith)).trans hcap
    nlinarith only [hs, hw, hlt, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  exact long_third_four D h ha hc

end Erdos361.Reciprocal
