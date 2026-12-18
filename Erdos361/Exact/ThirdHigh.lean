module

public import Erdos361.Exact.ThirdStability
import Erdos361.Exact.ThirdUpper
import Erdos361.Exact.ThirdWitness
import Erdos361.Exact.OuterPairs
import Erdos361.Reciprocal.Upper
import Mathlib.Tactic.Linarith

/-! # Exact counts from two thirds to 27/40 on multiples of sixty -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The reflected prefix inherits the lower density required by stability. -/
theorem third_high {c : ℝ} {N : ℕ → ℕ} (hc : 13 / 40 < c) (hch : c ≤ 1 / 3)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, 60 ∣ n → 3 * N n ≤ n →
      intervalMaximumSize (n - N n - 1) n = n / 4 + 1 := by
  filter_upwards [third_stability hc hch hN (1 / 100000) (by norm_num),
    hN.eventually (lt_mem_nhds hc), eventually_ge_atTop 1000000] with n hstab hlow hn
  intro h60 hr
  have h6 := (by decide : 6 ∣ 60).trans h60
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl : 13 * n ≤ 40 * N n := by
    exact_mod_cast (show 13 * (n : ℝ) ≤ 40 * N n by linarith [(lt_div_iff₀ hn').mp hlow])
  let M := n - N n - 1
  have hM : M < n := by unfold M; omega
  have hNM : N n = n - M - 1 := by unfold M; omega
  have hw := third_witness h6 hNM hM (by omega) hr
  refine le_antisymm ?_ hw
  obtain ⟨A, hA, ha, he⟩ := exists_intervalMaximumSize_avoider M n (by omega)
  let C := A ∩ Finset.Icc 1 (N n)
  have hsize : N n - n / 4 ≤ C.card := by
    have hp := outer_pairs (N := N n) (by omega) hA ha
    unfold C
    omega
  have hav : Avoids C n := fun B hB =>
    ha B (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hB).trans Finset.inter_subset_left))
  have hh := hstab h60 C Finset.inter_subset_right hav hsize
  have hsmall : 100000 * (Finset.Ioc (n / 4) (N n) \ C).card ≤ n := by
    exact_mod_cast (show 100000 * ((Finset.Ioc (n / 4) (N n) \ C).card : ℝ) ≤ n by linarith)
  rw [← he]
  apply third_upper h6 hn hNM hM hl hr hA ha
  exact (Nat.mul_le_mul_left 100000 (Finset.card_le_card
    (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.inter_subset_left))).trans hsmall

/-- The complementary floor reflects to n - floor(c n) - 1. -/
theorem maximumSizeReal_third_high {c : ℝ} (hc : 2 / 3 ≤ c) (hch : c < 27 / 40) :
    ∀ᶠ n in atTop, 60 ∣ n → maximumSizeReal c n = n / 4 + 1 := by
  let M (n : ℕ) := ⌊c * n⌋₊
  let N (n : ℕ) := n - M n - 1
  have hlt (n : ℕ) (hn : 0 < n) : M n < n := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact (Nat.floor_lt' hn.ne').mpr
      (by simpa using mul_lt_mul_of_pos_right (by linarith : c < 1) hn')
  have hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 - c)) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 3) le_rfl
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hdiff := abs_le.mp (Shared.abs_floor_sub_le (by linarith : 0 ≤ c) n)
    have h := hlt n hn
    unfold N
    rw [Nat.cast_sub (by omega : 1 ≤ n - M n), Nat.cast_sub h.le, Nat.cast_one]
    unfold M
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  filter_upwards [third_high (by linarith) (by linarith) hN, eventually_gt_atTop 0]
    with n h hn
  intro h60
  have hbound : 3 * N n ≤ n := by
    have : 2 * n ≤ 3 * M n + 3 := by
      unfold M
      exact_mod_cast (show 2 * (n : ℝ) ≤ 3 * (⌊c * n⌋₊ : ℝ) + 3 by
        linarith [Nat.lt_floor_add_one (c * n), mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)])
    unfold N
    omega
  have he := h h60 hbound
  rw [show n - N n - 1 = M n by have := hlt n hn; unfold N; omega] at he
  exact he

end Erdos361.Reciprocal
