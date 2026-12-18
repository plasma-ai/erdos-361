module

public import Erdos361.Exact.FourthTransferDefs
import Erdos361.Exact.FourthLocalFloors
import Erdos361.Exact.FourthLocalEleven
import Erdos361.Exact.ElevenSideLower
import Erdos361.Exact.FourthLocalThirteenLow
import Erdos361.Exact.FourthLocalThirteenHigh
import Erdos361.Exact.FourthLocalThirteenWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The two prime rows below one quarter

Both floor conventions keep the short prefix strictly between the
second and third thresholds. The strict count at the reflected cutoff
then gives the same correction of one for both primes.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

variable {p N n : ℕ} {s l b : ℝ} {A : Finset ℕ}

private theorem fourth_local_prime_cases (h : FourthRange p s l b N n)
    (hl : l ≤ s) (hu : s ≤ b) (hp : p ≠ 9) :
    (p = 11 ∧ 420 ∣ n ∧ ¬ 11 ∣ n ∧ 220 * n ≤ 1000 * N ∧ 1000 * N ≤ 240 * n) ∨
      (p = 13 ∧ 4620 ∣ n ∧ ¬ 13 ∣ n ∧ 225 * n ≤ 1000 * N ∧ 1000 * N ≤ 240 * n) := by
  have hn : (1000 : ℝ) ≤ n := by
    exact_mod_cast (show 1000 ≤ n from le_trans (by decide) h.hn)
  have hlow := (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg n)).trans h.hu
  have hhigh := h.hl.trans (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg n))
  obtain ⟨hd, hc⟩ := h.hd
  rcases hc with ⟨rfl, rfl, rfl, h11⟩ | ⟨rfl, rfl, rfl, hD, h13⟩ | ⟨h9, _⟩
  · refine Or.inl ⟨rfl, hd, h11, ?_, ?_⟩
    · exact_mod_cast (show 220 * (n : ℝ) ≤ 1000 * N by linarith only [hlow, hn])
    · exact_mod_cast (show 1000 * (N : ℝ) ≤ 240 * n by linarith only [hhigh, hn])
  · refine Or.inr ⟨rfl, hD, h13, ?_, ?_⟩
    · exact_mod_cast (show 225 * (n : ℝ) ≤ 1000 * N by linarith only [hlow, hn])
    · exact_mod_cast (show 1000 * (N : ℝ) ≤ 240 * n by linarith only [hhigh, hn])
  · exact (hp h9).elim

theorem fourth_local_prime_lower (h : FourthRange p s l b N n)
    (hl : l ≤ s) (hu : s ≤ b) (hp : p ≠ 9) :
    finalRampCount p 2 N n + 4 ≤ intervalMaximumSize N n ∧
      n / 2 - N + finalRampCount p 2 N n + 1 ≤ intervalMaximumSize (n - N - 1) n := by
  have hn := h.hn
  rcases fourth_local_prime_cases h hl hu hp with
    ⟨rfl, hd, h11, hlo, hhi⟩ | ⟨rfl, hd, h13, hlo, hhi⟩
  · rw [← fourth_ramp_eleven_high (N := N) hd h11 (by omega) (by omega)]
    exact ⟨eleven_side_lower (l := 2) hd h11 (by omega) (by decide) (by omega),
      eleven_side_lower (l := 7) hd h11 (by omega) (by decide) (by omega)⟩
  · rw [← fourth_ramp_thirteen_high (N := N) hd h13 (by omega) (by omega)]
    exact ⟨fourth_local_thirteen_lower (l := 2) hd h13 (by omega) (by decide) (by omega),
      fourth_local_thirteen_lower (l := 9) hd h13 (by omega) (by decide) (by omega)⟩

theorem fourth_local_prime_low (h : FourthRange p s l b N n)
    (hl : l ≤ s) (hu : s ≤ b) (hp : p ≠ 9)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hh : 10 ^ 18 * (multiplesInInterval N p \ A).card ≤ n) :
    A.card ≤ finalRampCount p 2 N n + 4 := by
  rcases fourth_local_prime_cases h hl hu hp with
    ⟨rfl, hd, h11, hlo, hhi⟩ | ⟨rfl, hd, h13, hlo, hhi⟩
  · exact fourth_local_eleven_low hd h11 h.hn hlo hhi hA ha hh
  · exact fourth_local_thirteen_low hd h13 h.hn hlo hhi hA ha hh

theorem fourth_local_prime_high (h : FourthRange p s l b N n)
    (hl : l ≤ s) (hu : s ≤ b) (hp : p ≠ 9)
    (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hh : 10 ^ 18 * (multiplesInInterval N p \ A).card ≤ n) :
    A.card ≤ n / 2 - N + finalRampCount p 2 N n + 1 := by
  have hn := h.hn
  rcases fourth_local_prime_cases h hl hu hp with
    ⟨rfl, hd, h11, hlo, hhi⟩ | ⟨rfl, hd, h13, hlo, hhi⟩
  · rw [← fourth_ramp_eleven_high (N := N) hd h11 (by omega) (by omega)]
    exact fourth_local_eleven_high hd h11 hn hlo hhi hA ha hh
  · rw [← fourth_ramp_thirteen_high (N := N) hd h13 (by omega) (by omega)]
    exact fourth_local_thirteen_high hd h13 hn hlo hhi hA ha hh

end Erdos361.Reciprocal
