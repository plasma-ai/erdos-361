module

public import Erdos361.Exact.FifthsBridgeCounts
import Mathlib.Tactic.NormNum

/-! # Floor losses at the two ends of the order-eleven range -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Three successive numerators have distinct residues. -/
private theorem fifths_bridge_three_loss {w m : ℕ} (hw : ¬ 11 ∣ w) (hm : 2 * w ≤ m) :
    11 * (m / 11 + (m - w) / 11 + (m - 2 * w) / 11) + 3 * w + 3 ≤ 3 * m := by
  have h₁ : m % 11 ≠ (m - w) % 11 := by omega
  have h₂ : (m - w) % 11 ≠ (m - 2 * w) % 11 := by omega
  have h₃ : m % 11 ≠ (m - 2 * w) % 11 := by omega
  omega

private theorem fifths_bridge_loss {n N M : ℕ} (hd : 420 ∣ n) (h11 : ¬ 11 ∣ n)
    (hN : 4 * n ≤ 10 * N) (hM : 5 * n ≤ 10 * M) :
    11 * finalRampCount 11 4 N n + n + 3 ≤ 5 * N ∧
    22 * finalRampCount 11 5 M n + 3 * n + 12 ≤ 12 * M := by
  have hw : ¬ 11 ∣ n / 10 := by omega
  have h := fifths_bridge_three_loss (m := N) hw (by omega)
  have h' := fifths_bridge_three_loss (m := M) hw (by omega)
  have h'' := fifths_bridge_three_loss (m := M - 3 * (n / 10)) hw (by omega)
  rw [Nat.sub_sub, Nat.sub_sub, show 3 * (n / 10) + n / 10 = 4 * (n / 10) by omega,
    show 3 * (n / 10) + 2 * (n / 10) = 5 * (n / 10) by omega] at h''
  norm_num [finalRampCount, Finset.sum_range_succ]
  omega

theorem fifths_bridge_left_floors {n N M : ℕ} (hd : 420 ∣ n) (h11 : ¬ 11 ∣ n)
    (hn : 10000 ≤ n) (hN : 4 * n ≤ 10 * N) (hM : 5 * n ≤ 10 * M)
    (hl : 50 * N ≤ 21 * n) (hu : 29 * n < 50 * (M + 1)) (hm : M < n) :
    fifthsBridgeLow N n = n / 10 + 2 ∧
      fifthsBridgeHigh (n - M - 1) n = n / 2 - (n - M - 1) + n / 10 + 1 := by
  obtain ⟨h, h'⟩ := fifths_bridge_loss hd h11 hN hM
  unfold fifthsBridgeLow fifthsBridgeHigh
  rw [ite_eq_right h11, ite_eq_right h11, show n - (n - M - 1) - 1 = M by omega]
  omega

theorem fifths_bridge_right_floors {n N M : ℕ} (hd : 420 ∣ n) (h11 : ¬ 11 ∣ n)
    (hN : 4 * n ≤ 10 * N) (hM : 5 * n ≤ 10 * M)
    (hl : 71 * n < 168 * (N + 1)) (hu : 168 * M ≤ 97 * n) :
    fifthsBridgeLow N n = N - 9 * n / 28 + 4 ∧
      fifthsBridgeHigh (n - M - 1) n = 5 * n / 28 + 2 := by
  obtain ⟨h, h'⟩ := fifths_bridge_loss hd h11 hN hM
  unfold fifthsBridgeLow fifthsBridgeHigh
  rw [ite_eq_right h11, ite_eq_right h11, show n - (n - M - 1) - 1 = M by omega]
  omega

end Erdos361.Reciprocal
