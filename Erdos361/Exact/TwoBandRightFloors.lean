module

public import Erdos361.Exact.TwoBandRightCounts
import Erdos361.Exact.TwoBandRightRampFloors
import Erdos361.Exact.ElevenSideExactMoving
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The fixed floors above two sevenths

The two-band count wins both comparisons with the order-eleven
ramp. At the later endpoint the short cutoff favors order ten,
but the reflected prefix is one site shorter when the cutoff is integral.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

private theorem right_floor (i j n : ℕ) : ⌊((i : ℝ) / j) * n⌋₊ = i * n / j := by
  rw [div_mul_eq_mul_div]
  simpa using Nat.floor_div_eq_div (K := ℝ) (i * n) j

private theorem two_band_right_ten_floor {n : ℕ} (hd : 4620 ∣ n) :
    let L := 921 * n / 3080
    let M := 2159 * n / 3080
    let D := (3 * n + 55) / 56
    max (D + 4) (L - 27 * n / 110 + 7) = 3 * n / 56 + 7 ∧
      n / 2 - 27 * n / 110 + 1 ≤ n / 2 - (n - M - 1) + D + 1 := by
  obtain ⟨w, rfl⟩ := hd
  have hw : 4620 * w = 9240 * (w / 2) ∨ 4620 * w = 9240 * (w / 2) + 4620 := by omega
  dsimp only
  rcases hw with h | h <;> rw [h] <;> omega

theorem two_band_right_real_of_moving {s B : ℝ} (hl : 2 / 7 < s) (hu : s ≤ B)
    (h : ∀ M : ℕ → ℕ, Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s) →
      ∀ᶠ n in atTop, TwoBandRightClass B n →
        intervalMaximumSize (M n) n = twoBandRightLow s (M n) n ∧
        intervalMaximumSize (n - M n - 1) n = twoBandRightHigh s (n - M n - 1) n) :
    ∀ᶠ n in atTop, TwoBandRightClass B n →
      maximumSizeReal s n = (if s = 921 / 3080 then 3 * n / 56 + 7 else (3 * n + 55) / 56 + 4) ∧
      maximumSizeReal (1 - s) n =
        n / 2 - (n - ⌊(1 - s) * n⌋₊ - 1) + (3 * n + 55) / 56 + 1 := by
  by_cases hb : B ≤ 921 / 3080
  · have he := eleven_side_fixed (s := s) (by linarith) (by linarith) (TwoBandRightClass B)
      (twoBandRightLow s) (twoBandRightHigh s) h
    filter_upwards [he] with n h
    intro hd
    rw [(h hd).1, (h hd).2]
    by_cases hs : s = 921 / 3080
    · have hp : 11 ∣ n := by
        rcases hd.2 with ⟨h, _⟩ | ⟨_, h⟩
        · linarith
        · exact h
      have hd' : 4620 ∣ n := (show Nat.Coprime 420 11 by decide).mul_dvd_of_dvd_of_dvd hd.1 hp
      have h₁ : ⌊((921 : ℝ) / 3080) * n⌋₊ = 921 * n / 3080 := by
        simpa using right_floor 921 3080 n
      have h₂ : ⌊(1 - (921 : ℝ) / 3080) * n⌋₊ = 2159 * n / 3080 := by
        rw [show (1 : ℝ) - 921 / 3080 = 2159 / 3080 by norm_num]
        simpa using right_floor 2159 3080 n
      obtain ⟨hlo, hhi⟩ := two_band_right_ten_floor hd'
      simp [twoBandRightLow, twoBandRightHigh, twoBandRightChoose, hs, hp, h₁, h₂,
        hlo, max_eq_left hhi]
    by_cases hr : s = 83 / 280 ∧ ¬ 11 ∣ n
    · have h₁ : ⌊((83 : ℝ) / 280) * n⌋₊ = 83 * n / 280 := by
        simpa using right_floor 83 280 n
      have h₂ : ⌊(1 - (83 : ℝ) / 280) * n⌋₊ = 197 * n / 280 := by
        rw [show (1 : ℝ) - 83 / 280 = 197 / 280 by norm_num]
        simpa using right_floor 197 280 n
      obtain ⟨hlo, hhi⟩ := two_band_right_ramp_floor hd.1 hr.2
      simp only [twoBandRightLow, twoBandRightHigh, twoBandRightChoose, ite_eq_left hr,
        ite_eq_right hs]
      rw [hr.1, h₁, h₂, max_eq_left hlo, max_eq_left hhi]
      exact ⟨rfl, rfl⟩
    · simp [twoBandRightLow, twoBandRightHigh, twoBandRightChoose, hs, hr]
  · exact Eventually.of_forall fun _ hd => (hb hd.le).elim

end Erdos361.Reciprocal
