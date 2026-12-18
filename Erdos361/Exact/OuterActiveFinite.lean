module

public import Erdos361.Exact.OuterActiveRoom
import Erdos361.Exact.BandCount
import Erdos361.Exact.BandHighLower
import Mathlib.Tactic.Ring

/-!
# A common finite margin for both interval counts

For width m above the reciprocal and deficit z below the next
reciprocal, the identity u = km + z leaves room for both counts
when z is at most three widths and k is at least six.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The triangular correction uses at most half the width. -/
private theorem outer_active_short {k m z : ℕ} (hm : 64 ≤ m) (hk : k * k ≤ m)
    (hz : z ≤ 3 * m) : 2 * triangularInverse (z + (k - 1) * k / 2 - 1) ≤ m := by
  let L := triangularInverse (z + (k - 1) * k / 2 - 1)
  have ht : L * (L + 1) / 2 ≤ z + (k - 1) * k / 2 - 1 := (triangularInverse_spec _).1
  change 2 * L ≤ m
  have hle := Nat.mul_le_mul_right k (Nat.sub_le k 1)
  rcases le_or_gt 16 (L + 1) with h | h
  · have := Nat.mul_le_mul_left L h
    omega
  · omega

/-- The finite budget controls the dense sum errors for k and k-1
terms as well as the boundary and complementary pair charges. -/
theorem outer_active_room {k n N u H : ℕ} (hk : 6 ≤ k) (hn : n = (k + 1) * u)
    (hkN : k * N ≤ n) (hz : n - k * N ≤ 3 * (N - u))
    (hw : u + 16 * (k + 1) ^ 6 * (H + 1) ≤ N) :
    OuterActiveRoom k n N u (triangularInverse (n - k * N + (k - 1) * k / 2 - 1)) H := by
  let m := N - u
  let z := n - k * N
  let L := triangularInverse (z + (k - 1) * k / 2 - 1)
  let B := outerActiveB k H
  let D := (k + 1) ^ 5 * (H + 1)
  have hN : u + m = N := Nat.add_sub_of_le (by omega)
  have hkm : k * u + k * m = k * N := by rw [← Nat.mul_add, hN]
  have hbudget : 16 * D + 16 * (k * D) ≤ m := by
    have he : 16 * D + 16 * (k * D) = 16 * (k + 1) ^ 6 * (H + 1) := by unfold D; ring
    rw [he]
    omega
  have hB : k * B + B + k * H + (k * k + k) ≤ D := by
    have hb := band_budget k H
    rw [Nat.succ_mul, Nat.mul_succ] at hb
    exact hb
  have hB' := Nat.mul_le_mul_left k (show k * B ≤ D by omega)
  have hm : 64 ≤ m := by omega
  have hL : 2 * L ≤ m := outer_active_short hm (by omega) hz
  have hpos : 0 < (k - 1) * k / 2 := by
    have := Nat.le_mul_of_pos_left k (show 0 < k - 1 by omega)
    omega
  have ht : z + (k - 1) * k / 2 - 1 < (L + 1) * (L + 2) / 2 :=
    (triangularInverse_spec _).2
  have hu : 6 * m + z ≤ u := by
    have := Nat.mul_le_mul_right m hk
    rw [Nat.succ_mul] at hn
    unfold z
    omega
  change z ≤ 3 * m at hz
  change OuterActiveRoom k n N u L H
  refine ⟨?_, by omega, ?_, ?_, ?_⟩
  · change z + (k - 1) * k / 2 ≤ _
    omega
  · change u + k * B + 4 * B + L + k ≤ N
    omega
  · change N + 2 * z + 4 * B ≤ 2 * u
    omega
  · change 2 * z + k * H + k * (k - 1) / 2 + B + k * (u + k * B + H + k) ≤ n
    have := Nat.mul_le_mul_left k (Nat.sub_le k 1)
    rw [Nat.succ_mul] at hn
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
    omega

/-- Both interval constructions work before imposing any density
assumption on a competing set. -/
theorem outer_active_lower {k n N : ℕ} (hk : 6 ≤ k) (heven : 2 ∣ n) (hd : k + 1 ∣ n)
    (hkN : k * N ≤ n) (hroom : OuterActiveRoom k n N (n / (k + 1))
      (triangularInverse (n - k * N + (k - 1) * k / 2 - 1)) 0) :
    outerActiveLow k N n ≤ intervalMaximumSize N n ∧
      n / 2 - n / (k + 1) + 1 ≤ intervalMaximumSize (n - N - 1) n := by
  have hn := (Nat.mul_div_cancel' hd).symm
  have hw := hroom.hwide
  have hf := hroom.hfit
  have hpos : 0 < (k - 1) * k / 2 := by
    have := Nat.le_mul_of_pos_left k (show 0 < k - 1 by omega)
    omega
  have ht := (triangularInverse_spec (n - k * N + (k - 1) * k / 2 - 1)).1
  have hlo := band_lower (M := N) (L := triangularInverse (n - k * N + (k - 1) * k / 2 - 1))
    (by omega) hn (by omega) (by omega) hkN (by omega) (by omega)
  refine ⟨?_, band_high_lower (by omega) hn (Nat.mul_div_cancel' heven).symm (by omega) hkN⟩
  unfold outerActiveLow
  omega

end Erdos361.Reciprocal
