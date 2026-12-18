module

public import Erdos361.Exact.SquareRootBound
import Erdos361.Exact.FifthSeven
import Mathlib.Tactic.Linarith

/-! # The two-term estimate on the first order-seven ramp -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The two floor errors in the common prefix count cost at most
twelve sevenths. The reflected count also subtracts the prefix length. -/
private theorem fifth_seven_linear {s : ℝ} {X n : ℕ} (hd : 60 ∣ n)
    (hl : n / 6 + 1000 ≤ X) (hu : 5 * X + 1000 ≤ n) (hX : |(X : ℝ) - s * n| ≤ 2) :
    |((sevenCount X n + 3 : ℕ) : ℝ) - (2 * s - 1 / 6) / 7 * n| ≤ 4 ∧
    |((n / 2 - X + sevenCount X n + 1 : ℕ) : ℝ) - (10 / 21 - 5 * s / 7) * n| ≤ 3 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hX
  let R := sevenCount X n
  have hr : 12 * (X : ℝ) ≤ 42 * R + n + 72 ∧ 42 * (R : ℝ) + n ≤ 12 * X := by
    exact_mod_cast (show 12 * X ≤ 42 * R + n + 72 ∧ 42 * R + n ≤ 12 * X by
      unfold R sevenCount
      omega)
  have hh : 2 * ((n / 2 : ℕ) : ℝ) = n := by
    exact_mod_cast (show 2 * (n / 2) = n by omega)
  constructor
  · rw [Nat.cast_add, Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith only [hlo, hr.1], by linarith only [hhi, hr.2]⟩
  · rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : X ≤ n / 2), Nat.cast_one]
    exact abs_le.mpr ⟨by linarith only [hhi, hh, hr.1], by linarith only [hlo, hh, hr.2]⟩

/-- Both cutoffs have bounded errors from the order-seven lines. -/
theorem square_root_fifth_seven {s : ℝ} (hl : 1 / 6 < s) (hu : s < 1 / 5) :
    SquareRootBound s (fun n => 60 ∣ n ∧ ¬ 7 ∣ n) ∧
      SquareRootBound (1 - s) (fun n => 60 ∣ n ∧ ¬ 7 ∣ n) := by
  constructor <;> apply square_root_of_linear (by linarith)
  · refine ⟨{(2 * s - 1 / 6) / 7}, 4, ?_⟩
    filter_upwards [fifth_seven_real hl hu, fifth_real_room hl hu] with n h hroom
    rintro ⟨hd, h7⟩
    obtain ⟨h₁, h₂⟩ := hroom.2.2 _ (Or.inl rfl)
    refine ⟨(2 * s - 1 / 6) / 7, by simp, ?_⟩
    rw [(h hd h7).1]
    exact (fifth_seven_linear hd h₁ h₂ (Shared.abs_floor_sub_le (by linarith) n)).1
  · refine ⟨{10 / 21 - 5 * s / 7}, 3, ?_⟩
    filter_upwards [fifth_seven_real hl hu, fifth_real_room hl hu] with n h hroom
    rintro ⟨hd, h7⟩
    obtain ⟨h₁, h₂⟩ := hroom.2.2 _ (Or.inr rfl)
    refine ⟨10 / 21 - 5 * s / 7, by simp, ?_⟩
    have hN := Shared.abs_reflectedCutoff_sub_le (show 0 ≤ 1 - s by linarith) (by linarith) n
    rw [sub_sub_cancel] at hN
    rw [(h hd h7).2]
    exact (fifth_seven_linear hd h₁ h₂ hN).2

end Erdos361.Reciprocal
