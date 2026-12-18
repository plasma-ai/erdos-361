module

public import Erdos361.Exact.FinalSwitchFloors
public import Erdos361.Exact.SquareRootBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The two-band plateau above two sevenths

For moving cutoffs the two endpoints admit additional candidates.
For the two real floors, only the short count at 921/3080 changes.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

def TwoBandRightClass (B : ℝ) (n : ℕ) : Prop :=
  420 ∣ n ∧ ((B = 83 / 280 ∧ ¬ 11 ∣ n) ∨ (B = 921 / 3080 ∧ 11 ∣ n))

theorem TwoBandRightClass.le {B : ℝ} {n : ℕ} (hd : TwoBandRightClass B n) : B ≤ 921 / 3080 := by
  rcases hd.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith only [h]

noncomputable def twoBandRightChoose (s : ℝ) (n Y R T : ℕ) : ℕ :=
  if s = 83 / 280 ∧ ¬ 11 ∣ n then max Y R
  else if s = 921 / 3080 ∧ 11 ∣ n then max Y T else Y

noncomputable def twoBandRightLow (s : ℝ) (N n : ℕ) : ℕ :=
  twoBandRightChoose s n ((3 * n + 55) / 56 + 4)
    (finalRampCount 11 2 N n + 4) (N - 27 * n / 110 + 7)

noncomputable def twoBandRightHigh (s : ℝ) (M n : ℕ) : ℕ :=
  twoBandRightChoose s n (n / 2 - (n - M - 1) + (3 * n + 55) / 56 + 1)
    (finalRampCount 11 7 M n + 4) (n / 2 - 27 * n / 110 + 1)

theorem square_root_two_band_right_of_real {s B : ℝ} (hl : 2 / 7 < s) (hu : s ≤ B)
    (he : ∀ᶠ n in atTop, TwoBandRightClass B n →
      maximumSizeReal s n = (if s = 921 / 3080 then 3 * n / 56 + 7 else (3 * n + 55) / 56 + 4) ∧
      maximumSizeReal (1 - s) n =
        n / 2 - (n - ⌊(1 - s) * n⌋₊ - 1) + (3 * n + 55) / 56 + 1) :
    SquareRootBound s (TwoBandRightClass B) ∧
      SquareRootBound (1 - s) (TwoBandRightClass B) := by
  constructor
  · apply square_root_of_linear (by linarith)
    refine ⟨{3 / 56}, 7, ?_⟩
    filter_upwards [he] with n h
    intro hd
    refine ⟨3 / 56, by simp, ?_⟩
    have hr : 3 * n ≤ 56 * maximumSizeReal s n ∧
        56 * maximumSizeReal s n ≤ 3 * n + 392 := by
      rw [(h hd).1]
      split <;> omega
    have hr' : 3 * (n : ℝ) ≤ 56 * maximumSizeReal s n ∧
        56 * (maximumSizeReal s n : ℝ) ≤ 3 * n + 392 := by exact_mod_cast hr
    exact abs_le.mpr ⟨by linarith only [hr'.1], by linarith only [hr'.2]⟩
  · by_cases hb : B ≤ 921 / 3080
    · apply square_root_of_linear (by linarith)
      refine ⟨{1 / 2 - s + 3 / 56}, 3, ?_⟩
      filter_upwards [he, eventually_gt_atTop 0] with n h hn
      intro hd
      refine ⟨1 / 2 - s + 3 / 56, by simp, ?_⟩
      let M := ⌊(1 - s) * n⌋₊
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h₁ := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ 1 - s) hn'.le)
      have h₂ := Nat.lt_floor_add_one ((1 - s) * n)
      have hM : M < n := (Nat.floor_lt' hn.ne').mpr (by
        simpa using mul_lt_mul_of_pos_right (by linarith : 1 - s < 1) hn')
      have hN : n < 2 * M + 2 := by
        exact_mod_cast (show (n : ℝ) < 2 * M + 2 by
          linarith [mul_le_mul_of_nonneg_right (by linarith : 1 / 2 ≤ 1 - s) hn'.le])
      let X := maximumSizeReal (1 - s) n
      have hr : 56 * M ≤ 56 * X + 25 * n ∧ 56 * X + 25 * n ≤ 56 * M + 168 := by
        unfold X
        rw [(h hd).2]
        omega
      have hr' : 56 * (M : ℝ) ≤ 56 * X + 25 * n ∧
          56 * (X : ℝ) + 25 * n ≤ 56 * M + 168 := by exact_mod_cast hr
      exact abs_le.mpr ⟨by linarith only [hr'.1, h₂], by linarith only [hr'.2, h₁]⟩
    · exact ⟨0, Eventually.of_forall fun _ hd => (hb hd.le).elim⟩

end Erdos361.Reciprocal
