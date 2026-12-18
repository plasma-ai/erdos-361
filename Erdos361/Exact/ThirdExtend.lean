module

public import Erdos361.Exact.ThirdExtendTransfer
public import Erdos361.Exact.SquareRootBound
import Erdos361.Exact.BandCountExact
import Erdos361.Exact.ThirdExtendUpper
import Erdos361.Exact.ThirdWitness
import Erdos361.Exact.OuterPairs
import Erdos361.Exact.TriangularEstimate
import Erdos361.Reciprocal.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Both counts between nineteen sixtieths and one third

The interval forced by the profile gives the triangular correction
at the lower cutoff. The reflected prefix has the same stability
threshold and a constant correction.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

/-- Moving cutoffs include both integer roundings of the endpoint. -/
theorem third_extend_exact {s : ℝ} (hl : 19 / 60 < s) (hu : s ≤ 1 / 3)
    (hc : ThirdExtendProfile s) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 60 ∣ n → 3 * M n ≤ n →
      intervalMaximumSize (M n) n = M n - n / 4 + 2 + triangularInverse (n - 3 * M n + 2) ∧
      intervalMaximumSize (n - M n - 1) n = n / 4 + 1 := by
  have hstable := third_extend_stable hl hu hc hM
  have hlow := band_exact_of_stability (k := 3) (P := fun n => 60 ∣ n)
    (by decide) (by norm_num; linarith) hM hstable
  filter_upwards [hlow, hstable (1 / 100000) (by norm_num), hM.eventually (lt_mem_nhds hl),
    eventually_ge_atTop 1000000] with n he hstab hcut hn
  intro hd hr
  constructor
  · convert he hd ((by decide : 4 ∣ 60).trans hd) hr using 2
    congr 1
  have h6 := (by decide : 6 ∣ 60).trans hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hbound : 19 * n ≤ 60 * M n := by
    exact_mod_cast (show 19 * (n : ℝ) ≤ 60 * M n by linarith [(lt_div_iff₀ hn').mp hcut])
  let N := n - M n - 1
  have hN : N < n := by unfold N; omega
  have hMN : M n = n - N - 1 := by unfold N; omega
  have hw := third_witness h6 hMN hN (by omega) hr
  refine le_antisymm ?_ hw
  obtain ⟨A, hA, ha, heq⟩ := exists_intervalMaximumSize_avoider N n (by omega)
  let C := A ∩ Icc 1 (M n)
  have hsize : M n - n / 4 ≤ C.card := by
    have hp := outer_pairs (N := M n) (by omega) hA ha
    unfold C
    omega
  have hav : Avoids C n := fun B hB =>
    ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans inter_subset_left))
  have hh := hstab hd C inter_subset_right hav hsize
  have hsmall : 100000 * (Ioc (n / 4) (M n) \ C).card ≤ n := by
    exact_mod_cast (show 100000 * ((Ioc (n / 4) (M n) \ C).card : ℝ) ≤ n by linarith)
  rw [← heq]
  apply third_extend_upper h6 hn hMN hN hbound hr hA ha
  exact (Nat.mul_le_mul_left 100000 (card_le_card
    (sdiff_subset_sdiff (Subset.refl _) inter_subset_left))).trans hsmall

theorem third_extend_real {s : ℝ} (hl : 19 / 60 < s) (hu : s ≤ 1 / 3)
    (hc : ThirdExtendProfile s) :
    ∀ᶠ n in atTop, 60 ∣ n →
      maximumSizeReal s n =
        ⌊s * n⌋₊ - n / 4 + 2 + triangularInverse (n - 3 * ⌊s * n⌋₊ + 2) ∧
      maximumSizeReal (1 - s) n = n / 4 + 1 := by
  have hs : 0 ≤ s := by linarith
  have hM : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) atTop (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le le_rfl (Eventually.of_forall (Shared.abs_floor_sub_le hs))
  let N (n : ℕ) := n - ⌊(1 - s) * n⌋₊ - 1
  have hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
    refine Eventually.of_forall fun n => ?_
    simpa only [sub_sub_cancel] using
      Shared.abs_reflectedCutoff_sub_le (show 0 ≤ 1 - s by linarith) (by linarith) n
  filter_upwards [third_extend_exact hl hu hc (M := fun n => ⌊s * n⌋₊) hM,
    third_extend_exact hl hu hc hN, eventually_gt_atTop 0] with n hm hn hn0
  intro hd
  have hmul := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) n)
  have hlow : 3 * ⌊s * n⌋₊ ≤ n := by
    exact_mod_cast (show 3 * (⌊s * n⌋₊ : ℝ) ≤ n by
      linarith [Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg n))])
  have hhigh : 2 * n ≤ 3 * ⌊(1 - s) * n⌋₊ + 3 := by
    exact_mod_cast (show 2 * (n : ℝ) ≤ 3 * (⌊(1 - s) * n⌋₊ : ℝ) + 3 by
      linarith [Nat.lt_floor_add_one ((1 - s) * n)])
  have hlt : ⌊(1 - s) * n⌋₊ < n := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    exact (Nat.floor_lt' hn0.ne').mpr
      (by simpa using mul_lt_mul_of_pos_right (show 1 - s < 1 by linarith) hn')
  have he := (hn hd (by unfold N; omega)).2
  rw [show n - N n - 1 = ⌊(1 - s) * n⌋₊ by unfold N; omega] at he
  exact ⟨(hm hd hlow).1, he⟩

/-- The triangular argument differs from its real approximation by at most five. -/
theorem square_root_third_extend {s : ℝ} (hl : 19 / 60 < s) (hu : s ≤ 1 / 3)
    (hc : ThirdExtendProfile s) :
    SquareRootBound s (fun n => 60 ∣ n) ∧ SquareRootBound (1 - s) (fun n => 60 ∣ n) := by
  have hs : 0 < s := by linarith
  have he := third_extend_real hl hu hc
  have hk : ⌊1 / s⌋₊ = 3 := by
    rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ hs, div_lt_iff₀ hs]
    norm_num
    constructor <;> linarith
  have h4 {n : ℕ} (hd : 60 ∣ n) : ((n / 4 : ℕ) : ℝ) = 1 / 4 * n := by
    linarith [show 4 * ((n / 4 : ℕ) : ℝ) = n by exact_mod_cast (show 4 * (n / 4) = n by omega)]
  constructor
  · apply square_root_of_rows hs ∅ 8
    filter_upwards [he] with n h
    intro hd
    refine Or.inr ⟨by linarith, ?_⟩
    have hn := Nat.cast_nonneg (α := ℝ) n
    have hM : n / 4 ≤ ⌊s * n⌋₊ := Nat.le_floor
      ((h4 hd).le.trans (mul_le_mul_of_nonneg_right (by linarith : 1 / 4 ≤ s) hn))
    have hlo := Nat.floor_le (mul_nonneg hs.le hn)
    have hhi := Nat.lt_floor_add_one (s * n)
    have h3 : 3 * ⌊s * n⌋₊ ≤ n := by
      exact_mod_cast (show 3 * (⌊s * n⌋₊ : ℝ) ≤ n by
        linarith [mul_le_mul_of_nonneg_right hu hn])
    have hx : 0 ≤ (1 - 3 * s) * n := mul_nonneg (by linarith) hn
    have hgap : |((n - 3 * ⌊s * n⌋₊ + 2 : ℕ) : ℝ) - (1 - 3 * s) * n| ≤ 5 := by
      rw [Nat.cast_add, Nat.cast_sub h3, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨h₁, h₂⟩ := abs_le.mp (triangularInverse_approx hx hgap)
    have hr : Real.sqrt (2 * 5) ≤ 4 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    rw [(h hd).1, Nat.cast_add, Nat.cast_add, Nat.cast_sub hM, Nat.cast_ofNat, h4 hd,
      intervalSlope, intervalRoot, hk, Nat.cast_ofNat, show (3 : ℝ) + 1 = 4 by norm_num]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · apply square_root_of_linear (by linarith)
    refine ⟨{1 / 4}, 1, ?_⟩
    filter_upwards [he] with n h
    intro hd
    refine ⟨1 / 4, mem_singleton_self _, ?_⟩
    rw [(h hd).2, Nat.cast_add, Nat.cast_one, h4 hd]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Erdos361.Reciprocal
