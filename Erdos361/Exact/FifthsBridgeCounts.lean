module

public import Erdos361.Exact.FifthsBridgeControl
import Erdos361.Exact.FifthsBridgeWitness
import Erdos361.Exact.FifthsLower
import Erdos361.Exact.FinalSwitchEleven
import Erdos361.Exact.FinalSwitchBands

/-! # Attaining all three candidates between two fifths and three sevenths -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The lower prefix ends at N. -/
def fifthsBridgeLow (N n : ℕ) : ℕ :=
  max (max (n / 10 + 2) (N - 9 * n / 28 + 4))
    (if 11 ∣ n then 0 else finalRampCount 11 4 N n + 3)

/-- For the reflected cutoff the strict prefix ends at N. -/
def fifthsBridgeHigh (N n : ℕ) : ℕ :=
  max (max (n / 2 - N + n / 10 + 1) (5 * n / 28 + 2))
    (if 11 ∣ n then 0 else finalRampCount 11 5 (n - N - 1) n + 3)

theorem fifths_bridge_lower {n N : ℕ} (hd : 420 ∣ n) (hn : 1000 ≤ n)
    (hl : 2 * n ≤ 5 * N) (hu : N < 3 * n / 7) :
    fifthsBridgeLow N n ≤ intervalMaximumSize N n ∧
      fifthsBridgeHigh N n ≤ intervalMaximumSize (n - N - 1) n := by
  obtain ⟨hf, hf'⟩ := fifths_lower_right (N := N) (by omega : 30 ∣ n) hn (by omega) (by omega)
  have h₇ := fifths_bridge_witness hd hn hl hu
  have h₇' : 5 * n / 28 + 2 ≤ intervalMaximumSize (n - N - 1) n := by
    have h := final_switch_bands_high_lower hd (by omega) (le_refl (3 * n / 7)) (by omega)
    have hmono : intervalMaximumSize (n - 3 * n / 7 - 1) n ≤ intervalMaximumSize (n - N - 1) n := by
      apply intervalMaximumSize_le
      intro A hA ha
      exact le_intervalMaximumSize (hA.trans (Finset.Icc_subset_Icc le_rfl (by omega))) ha
    omega
  unfold fifthsBridgeLow fifthsBridgeHigh
  refine ⟨max_le (max_le hf h₇) ?_, max_le (max_le hf' h₇') ?_⟩
  · split
    · exact Nat.zero_le _
    next h =>
      have := final_eleven_lower (M := N) hd h hn (by omega)
      rwa [ite_eq_right (by omega : ¬ 5 * n ≤ 10 * N)] at this
  · split
    · exact Nat.zero_le _
    next h =>
      have := final_eleven_lower (M := n - N - 1) hd h hn (by omega)
      rwa [ite_eq_left (by omega : 5 * n ≤ 10 * (n - N - 1))] at this

end Erdos361.Reciprocal
