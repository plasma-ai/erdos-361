module

public import Erdos361.Exact.BandCount
import Erdos361.Exact.BandCountMiddle
import Erdos361.Exact.BandHighBoundary
import Erdos361.Exact.BandHighLow
import Erdos361.Exact.BandHighSplit

/-!
# Complementary upper bound for a dense interval prefix

Write u = ⌊n/(k+1)⌋. With H holes, the prefix separates at z+B,
where z is the deficit n-kN and B is the error in the dense-sum
estimate. The empty-pair charges separate at N+2(z+B).
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A dense interval prefix gives the exact upper count, including
the boundary correction for nonintegral n/(k+1). -/
theorem band_high_upper {A : Finset ℕ} {k n N u h T : ℕ}
    (hk : 3 ≤ k) (hu : u = n / (k + 1)) (heven : n = 2 * h) (hkN : k * N ≤ n)
    (hT : T = u + if n % (k + 1) = 0 ∨ (Odd (k + 1) ∧ n % (k + 1) ≤ 2) then 0 else 1)
    (hA : A ⊆ Finset.Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hroom : (k + 1) ^ 5 * ((Finset.Ioc u N \ A).card + 1) + u + (n - k * N) ≤ N) :
    A.card ≤ h - T + 1 := by
  let H := (Finset.Ioc u N \ A).card
  let B := k * (k * (H + k) + 2)
  let z := n - k * N
  let W := N + 2 * (z + B)
  have hH : H = N - u - (A ∩ Finset.Ioc u N).card := by
    have hcount := Finset.card_sdiff_add_card_inter (Finset.Ioc u N) A
    rw [Nat.card_Ioc, Finset.inter_comm] at hcount
    unfold H
    omega
  have hz : n = k * N + z := (Nat.add_sub_of_le hkN).symm
  have hn : n = (k + 1) * u + n % (k + 1) := by
    rw [hu, Nat.add_comm, Nat.mod_add_div]
  have hnu : (k + 1) * u ≤ n := by omega
  have hhalf : 2 * u ≤ h := by
    have := Nat.mul_le_mul_right u (show 4 ≤ k + 1 by omega)
    omega
  have hB : 1 ≤ B := Nat.mul_pos (by omega) (by omega)
  have hwidth : u + z + k * B + B + k ≤ N := by
    have hb : (k + 1) * B + k * H + k * (k + 1) ≤ (k + 1) ^ 5 * (H + 1) := band_budget k H
    have : k ≤ k * (k + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos k)
    rw [Nat.succ_mul] at hb
    change (k + 1) ^ 5 * (H + 1) + u + z ≤ N at hroom
    omega
  have hscale : 3 * (N - u) + z ≤ u + k := by
    have hm := Nat.mul_le_mul_right (N - u) hk
    have hmod : n % (k + 1) < k + 1 := Nat.mod_lt _ (Nat.succ_pos k)
    rw [Nat.mul_sub k] at hm
    rw [Nat.succ_mul] at hn
    omega
  have hmul := Nat.mul_le_mul_right B hk
  have hW : W + 2 * B ≤ 2 * u := by unfold W; omega
  have hgap := band_high_gap hk hnu hz ha hH (B := B) rfl W hW
  apply band_high_split (S := z + B) heven (by unfold W; omega : N < W) (by omega)
    (by split at hT <;> omega) hA ha
  · intro x hx hsmall
    exact band_high_low heven hx (by omega) (by omega) (by unfold W; omega) (by omega) ha hgap
  · intro V hV _
    apply band_high_boundary hk hu heven hT (by rw [Nat.succ_mul]; omega) (by omega) hW ha
    intro y hy hyS
    exact band_no_intermediate (by omega) hnu hz.le ha hy hH rfl hyS.le

end Erdos361.Reciprocal
