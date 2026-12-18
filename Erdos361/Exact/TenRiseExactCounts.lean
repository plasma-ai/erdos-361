module

public import Erdos361.Exact.TenRiseTransfer
public import Erdos361.Exact.SquareRootBound
import Erdos361.Exact.TenRiseFinite
import Erdos361.Exact.TenRiseReflected
import Erdos361.Exact.TenLower
import Erdos361.Exact.TenLowerHigh
import Erdos361.Exact.OuterPairs
import Erdos361.Reciprocal.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Both exact counts on the rising order-ten segment

Pairing above the shorter prefix leaves the same first-band density
requirement for both columns. The reflected count is constant in the
cutoff, since each site lost in the third band adds one outer pair.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

/-- The two counts for an integer cutoff inside the upper half of
the third band, at least three sites below its upper endpoint. -/
private theorem ten_rise_counts {t N : ℕ} (ht : 1200000000 ≤ t)
    (hl : 65 * t ≤ 2 * N) (hu : N + 3 ≤ 33 * t)
    (hstab : ∀ A ⊆ Icc 1 N, Avoids A (110 * t) → N - 27 * t ≤ A.card →
      1000000000 * (Ioc (10 * t) (11 * t) \ A).card ≤ t) :
    intervalMaximumSize N (110 * t) = N - 27 * t + 7 ∧
      intervalMaximumSize (110 * t - N - 1) (110 * t) = 28 * t + 1 := by
  have h110 : 110 ∣ 110 * t := dvd_mul_right _ _
  let D := t / 1000000
  have hD : 1200 ≤ D := by unfold D; omega
  have hDt : 1000000 * D ≤ t := by unfold D; omega
  have hholes (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (ha : Avoids A (110 * t))
      (hs : N - 27 * t ≤ A.card) : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D := by
    have h := hstab A hA ha hs
    unfold D
    omega
  constructor
  · have hw := ten_lower_near (M := N) h110 (by omega) (by omega)
    simp only [tenLowerValue] at hw
    split_ifs at hw <;> try omega
    refine le_antisymm (intervalMaximumSize_le ?_) (by omega)
    intro A hA ha
    by_cases hs : N - 27 * t ≤ A.card
    · have h := ten_rise_low (z := 33 * t - N) (by omega) (by omega) hD (by omega)
        hA ha (hholes A hA ha hs) (by omega)
      omega
    · omega
  · have hw := ten_high_lower_near (M := 110 * t - N - 1) h110 (by omega) (by omega)
    refine le_antisymm (intervalMaximumSize_le ?_) (by omega)
    intro A hA ha
    by_contra! h
    let C := A ∩ Icc 1 N
    have hC : N - 27 * t ≤ C.card := by
      have hp := outer_pairs (N := N) (by omega) hA ha
      unfold C
      omega
    have hav : Avoids C (110 * t) := fun B hb =>
      ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left))
    have hh := hholes C inter_subset_right hav hC
    apply h.not_ge (ten_rise_high hA ha (by omega) (by omega) hD hDt ?_)
    exact (Nat.mul_le_mul_left _ (card_le_card
      (sdiff_subset_sdiff (Subset.refl _) (show C ⊆ A from inter_subset_left)))).trans hh

/-- The two columns for arbitrary integer cutoffs converging to an
interior ratio, including both roundings of a fixed real cutoff. -/
theorem ten_rise_exact_of_profile {s : ℝ} (hl : 921 / 3080 < s) (hu : s < 3 / 10)
    (hc : TenRiseControl s) {M : ℕ → ℕ} (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 4620 ∣ n →
      intervalMaximumSize (M n) n = M n - 27 * n / 110 + 7 ∧
      intervalMaximumSize (n - M n - 1) n = 14 * n / 55 + 1 := by
  have hs := ten_rise_stable hl hu hc hM (1 / 110000000000) (by norm_num)
  have htop := hM.add (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ))
  rw [add_zero] at htop
  filter_upwards [hs, hM.eventually (lt_mem_nhds hl), htop.eventually (gt_mem_nhds hu),
    eventually_ge_atTop (110 * 1200000000)] with n hstab hlo hhi hn
  intro hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h₁ : 65 * n ≤ 220 * M n := by
    exact_mod_cast (show 65 * (n : ℝ) ≤ 220 * M n by linarith [(lt_div_iff₀ hn').mp hlo])
  have h₂ : 10 * (M n + 3) ≤ 3 * n := by
    rw [← add_div, div_lt_iff₀ hn'] at hhi
    exact_mod_cast (show 10 * ((M n : ℝ) + 3) ≤ 3 * n by linarith)
  obtain ⟨t, rfl⟩ := (by decide : 110 ∣ 4620).trans hd
  rw [show 27 * (110 * t) / 110 = 27 * t by omega, show 14 * (110 * t) / 55 = 28 * t by omega]
  apply ten_rise_counts (by omega) (by omega) (by omega)
  intro A hA ha hsize
  have h := hstab hd A hA ha (by omega)
  rw [show 110 * t / 11 = 10 * t by omega, show 110 * t / 10 = 11 * t by omega] at h
  exact_mod_cast (show 1000000000 * ((Ioc (10 * t) (11 * t) \ A).card : ℝ) ≤ t by
    push_cast at h
    linarith)

theorem ten_rise_real_of_profile {s : ℝ} (hl : 921 / 3080 < s) (hu : s < 3 / 10)
    (hc : TenRiseControl s) :
    ∀ᶠ n in atTop, 4620 ∣ n →
      maximumSizeReal s n = ⌊s * n⌋₊ - 27 * n / 110 + 7 ∧
      maximumSizeReal (1 - s) n = 14 * n / 55 + 1 := by
  have hs : 0 ≤ s := by linarith
  have hM : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) atTop (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le le_rfl (Eventually.of_forall (Shared.abs_floor_sub_le hs))
  let N (n : ℕ) := n - ⌊(1 - s) * n⌋₊ - 1
  have hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
    refine Eventually.of_forall fun n => ?_
    simpa only [sub_sub_cancel] using
      Shared.abs_reflectedCutoff_sub_le (show 0 ≤ 1 - s by linarith) (by linarith) n
  filter_upwards [ten_rise_exact_of_profile hl hu hc (M := fun n => ⌊s * n⌋₊) hM,
    ten_rise_exact_of_profile hl hu hc hN, eventually_gt_atTop 0] with n hm hn hn0
  intro hd
  have hlt : ⌊(1 - s) * n⌋₊ < n := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    exact (Nat.floor_lt' hn0.ne').mpr
      (by simpa using mul_lt_mul_of_pos_right (show 1 - s < 1 by linarith) hn')
  have he := (hn hd).2
  rw [show n - N n - 1 = ⌊(1 - s) * n⌋₊ by unfold N; omega] at he
  exact ⟨(hm hd).1, he⟩

/-- The errors in the two linear counts are bounded by seven and one. -/
theorem square_root_ten_rise_of_profile {s : ℝ} (hl : 921 / 3080 < s) (hu : s < 3 / 10)
    (hc : TenRiseControl s) :
    SquareRootBound s (fun n => 4620 ∣ n) ∧ SquareRootBound (1 - s) (fun n => 4620 ∣ n) := by
  have he := ten_rise_real_of_profile hl hu hc
  constructor
  · apply square_root_of_linear (by linarith)
    refine ⟨{s - 27 / 110}, 7, ?_⟩
    filter_upwards [he] with n h
    intro hd
    refine ⟨s - 27 / 110, mem_singleton_self _, ?_⟩
    have hq : ((27 * n / 110 : ℕ) : ℝ) = 27 / 110 * n := by
      have ha := (by decide : 110 ∣ 4620).trans hd
      have hr : 110 * ((27 * n / 110 : ℕ) : ℝ) = 27 * n := by
        exact_mod_cast (show 110 * (27 * n / 110) = 27 * n by omega)
      linarith
    have hn := Nat.cast_nonneg (α := ℝ) n
    have hle : 27 * n / 110 ≤ ⌊s * n⌋₊ := Nat.le_floor
      (hq.le.trans (mul_le_mul_of_nonneg_right (show 27 / 110 ≤ s by linarith) hn))
    have hlo := Nat.floor_le (mul_nonneg (show 0 ≤ s by linarith) hn)
    have hhi := Nat.lt_floor_add_one (s * n)
    rw [(h hd).1, Nat.cast_add, Nat.cast_sub hle, hq, Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · apply square_root_of_linear (by linarith)
    refine ⟨{14 / 55}, 1, ?_⟩
    filter_upwards [he] with n h
    intro hd
    refine ⟨14 / 55, mem_singleton_self _, ?_⟩
    have ha := (by decide : 55 ∣ 4620).trans hd
    have hr : 55 * ((14 * n / 55 : ℕ) : ℝ) = 14 * n := by
      exact_mod_cast (show 55 * (14 * n / 55) = 14 * n by omega)
    rw [(h hd).2, Nat.cast_add, Nat.cast_one]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Erdos361.Reciprocal
