module

public import Erdos361.Exact.ThirteenJoinData
import Erdos361.Exact.ThirteenJoinTripled
import Erdos361.UpperBound.Rows.Row26.Low
import Erdos361.UpperBound.Rows.T5b.Reverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Reverse pairing at eleven thirty-sixths

For small scales the full windows pair within the tripled budget.
For larger scales compare the two shifted allocations. The number
of full windows is at least thirteen, which makes their bounds
incompatible at equality.
-/

@[expose] public section

namespace Erdos361.Reciprocal

theorem thirteen_join_low {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : ThirteenJoinData U S P a) (hb : a ≤ 133 / 5720) : False := by
  let K := ⌊11 / 36 / a⌋₊
  have ha := D.ha
  have hm := D.hm
  have hk : (K : ℝ) * a ≤ 11 / 36 :=
    (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg (by norm_num) ha.le))
  rcases le_total a (1 / 60) with h | h
  · have hk' : 11 / 36 < ((K : ℝ) + 1) * a :=
      (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (11 / 36 / a))
    have hp := T5b.profile_le_of_reversePairs D.hP hk'.le
      (T5b.reversePairs_of_gate (Q := fun T => T ≤ 11 / 36 + 2 * a ∧ 3 * T ≤ 1 + a) ha.le
        (by linarith) ⟨by linarith, by linarith⟩ fun t v ht hv hts hvs hQ =>
          thirteen_join_tripled_small D h ht hts hv hvs hQ.1 hQ.2)
    linarith
  have hK : 13 ≤ K := Nat.le_floor (by rw [le_div_iff₀ ha]; push_cast; linarith)
  have hKa := mul_le_mul_of_nonneg_right (show (13 : ℝ) ≤ K by exact_mod_cast hK) ha.le
  have hp := Row26.shiftedAllocation_of_gate (s := 11 / 36) D.hP (by norm_num) ha (by linarith)
    (fun _ _ => thirteen_join_tripled_shifted D h (by linarith))
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hp
  rcases le_total (11 / 36 - 1 / 6 - (3 * K - 2) * a / 6) 0 with htrim | htrim
  · rw [max_eq_left htrim] at h₂
    linarith
  · rw [max_eq_right htrim] at h₂
    linarith

end Erdos361.Reciprocal
