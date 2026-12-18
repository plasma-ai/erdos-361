module

public import Erdos361.Exact.FifthsBridgeApprox
import Erdos361.Exact.FifthsBridgeLocal
public import Erdos361.Exact.FifthsBridgeStability
import Erdos361.Exact.OuterPairs
import Mathlib.Tactic.Linarith

/-! # From the profile classification to the two exact counts -/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

theorem fifths_bridge_prefix {s : ℝ} {D : ℕ → Prop} {N : ℕ → ℕ}
    (hl : 2 / 5 < s) (hu : s < 3 / 7) (hc : FifthsBridgeOn s D)
    (h₁ : ∀ᶠ n in atTop, (N n : ℝ) ≤ s * n)
    (h₂ : ∀ᶠ n in atTop, s * n ≤ (N n : ℝ) + 1) :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n → D n →
      intervalMaximumSize (N n) n = fifthsBridgeLow (N n) n ∧
      intervalMaximumSize (n - N n - 1) n = fifthsBridgeHigh (N n) n ∧
      2 * n ≤ 5 * N n ∧ N n < 3 * n / 7 := by
  have hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 1) le_rfl
    filter_upwards [h₁, h₂] with n h h'
    rw [abs_le]
    constructor <;> linarith
  filter_upwards [fifths_bridge_stability hc hl hu hN (10 ^ 20), eventually_ge_atTop (10 ^ 20),
    hN.eventually (lt_mem_nhds hl), hN.eventually (gt_mem_nhds hu), h₁, h₂]
    with n h hn hlo hhi h₁ h₂
  intro hd hD
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlow : 2 * n ≤ 5 * N n := by
    exact_mod_cast (show 2 * (n : ℝ) ≤ 5 * N n by linarith [(lt_div_iff₀ hn').mp hlo])
  have hhigh : N n < 3 * n / 7 := by
    have : 7 * N n < 3 * n := by
      exact_mod_cast (show 7 * (N n : ℝ) < 3 * n by linarith [(div_lt_iff₀ hn').mp hhi])
    omega
  obtain ⟨hL, hH⟩ := fifths_bridge_lower hd (by omega) hlow hhigh
  obtain ⟨he, he'⟩ := fifths_bridge_approx hd hlow hhigh h₁ h₂
  obtain ⟨he, _⟩ := abs_le.mp he
  obtain ⟨he', _⟩ := abs_le.mp he'
  refine ⟨le_antisymm ?_ hL, le_antisymm ?_ hH, hlow, hhigh⟩
  · apply intervalMaximumSize_le
    intro A hA ha
    rcases le_total A.card (fifthsBridgeLow (N n) n) with hle | hle
    · exact hle
    have hcomp : FifthsBridgeCompetitive s n A := by
      unfold FifthsBridgeCompetitive
      linarith [Nat.cast_le (α := ℝ) |>.mpr hle]
    have hh := h hd hD A hA ha hcomp
    rw [← inter_eq_left.mpr hA] at hh hcomp
    exact (fifths_bridge_local hd hn hlow hhigh h₁ h₂ ha hcomp hh).1 hA
  · apply intervalMaximumSize_le
    intro A hA ha
    rcases le_total A.card (fifthsBridgeHigh (N n) n) with hle | hle
    · exact hle
    have hp := outer_pairs (N := N n) (by omega) hA ha
    have hcomp : FifthsBridgeCompetitive s n (A ∩ Icc 1 (N n)) := by
      have hcard : fifthsBridgeHigh (N n) n ≤ (A ∩ Icc 1 (N n)).card + (n / 2 - N n) := by omega
      have hcast := (Nat.cast_le (α := ℝ)).mpr hcard
      rw [Nat.cast_add] at hcast
      unfold FifthsBridgeCompetitive
      linarith
    have hav : Avoids (A ∩ Icc 1 (N n)) n :=
      fun B hb => ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left))
    have hh := h hd hD _ inter_subset_right hav hcomp
    exact (fifths_bridge_local hd hn hlow hhigh h₁ h₂ ha hcomp hh).2 hA

theorem fifths_bridge_round {s : ℝ} (hl : 2 / 5 < s) (hu : s < 3 / 7) :
    ∀ᶠ n : ℕ in atTop,
      let N := n - ⌊(1 - s) * n⌋₊ - 1
      n - N - 1 = ⌊(1 - s) * n⌋₊ ∧ (N : ℝ) ≤ s * n ∧ s * n ≤ (N : ℝ) + 1 := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let M := ⌊(1 - s) * n⌋₊
  have hM : (M : ℝ) ≤ (1 - s) * n := Nat.floor_le (mul_nonneg (by linarith) hn'.le)
  have hM' : (1 - s) * n < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmn : M < n := by exact_mod_cast (show (M : ℝ) < n by
    linarith [mul_lt_mul_of_pos_right (show 1 - s < 1 by linarith) hn'])
  have he : ((n - M - 1 : ℕ) : ℝ) + M + 1 = n := by
    exact_mod_cast (show n - M - 1 + M + 1 = n by omega)
  exact ⟨show n - (n - M - 1) - 1 = M by omega, by linarith, by linarith⟩

theorem fifths_bridge_counts_on {s : ℝ} {D : ℕ → Prop} (hl : 2 / 5 < s) (hu : s < 3 / 7)
    (hc : FifthsBridgeOn s D) :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n → D n →
      maximumSizeReal s n = fifthsBridgeLow ⌊s * n⌋₊ n ∧
      maximumSizeReal (1 - s) n = fifthsBridgeHigh (n - ⌊(1 - s) * n⌋₊ - 1) n := by
  have hr := fifths_bridge_round hl hu
  filter_upwards [hr, fifths_bridge_prefix (N := fun n => ⌊s * n⌋₊) hl hu hc
    (Eventually.of_forall fun n => Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n)))
    (Eventually.of_forall fun _ => (Nat.lt_floor_add_one _).le),
    fifths_bridge_prefix (N := fun n => n - ⌊(1 - s) * n⌋₊ - 1) hl hu hc
      (hr.mono fun _ h => h.2.1) (hr.mono fun _ h => h.2.2)] with n h hL hH
  intro hd hD
  have he := (hH hd hD).2.1
  rw [h.1] at he
  exact ⟨(hL hd hD).1, he⟩

theorem fifths_bridge_counts {s : ℝ} (hl : 2 / 5 < s) (hu : s < 3 / 7)
    (hc : FifthsBridgeControl s) :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n →
      maximumSizeReal s n = fifthsBridgeLow ⌊s * n⌋₊ n ∧
      maximumSizeReal (1 - s) n = fifthsBridgeHigh (n - ⌊(1 - s) * n⌋₊ - 1) n := by
  have hc' : FifthsBridgeOn s (fun _ => True) := by
    intro U S P a m hP hd _ ha he hm
    exact hc hP hd ha he hm
  exact (fifths_bridge_counts_on hl hu hc').mono fun _ h hd => h hd trivial

end Erdos361.Reciprocal
