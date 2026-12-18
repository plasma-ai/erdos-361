module

public import Erdos361.Exact.FourTransfer
public import Erdos361.UpperBound.Shared.Profile
import Erdos361.Exact.FourZero
import Erdos361.Exact.FourSmall
import Erdos361.Exact.FourLarge
import Erdos361.Exact.OuterPairs
import Erdos361.Exact.OuterWitness
import Erdos361.Exact.ResidueLower
import Mathlib.Tactic.Linarith

/-!
# Quarter-density counts above one third

For targets divisible by thirty but not four, the scale of the
smallest positive monoid member vanishes. The quarter prefix then
forces both formulas, even if the cutoff varies with the target.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

theorem four_control {s : ℝ} (hl : 1 / 3 < s) (hu : s < 2 / 5) : FourControl 30 s := by
  intro U S P a hP hS _ ha hm
  rcases ha.eq_or_lt with he | hp
  · exact four_zero hP hS hl hu he.symm hm
  rcases lt_or_ge a (s / 3) with h | h
  · exact (four_small hP hS hp hl hu h hm).elim
  · exact (four_large hP hS hl hu h hm).elim

/-- The same classification at the prefix supplies both counts. -/
theorem four_exact_of_control {d : ℕ} {s : ℝ} {M : ℕ → ℕ} (hd : 6 ∣ d)
    (hl : 1 / 4 < s) (hu : s < 9 / 20) (hc : FourControl d s)
    (hlim : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, d ∣ n → ¬ 4 ∣ n →
      intervalMaximumSize (M n) n = M n / 4 + 2 ∧
      intervalMaximumSize (n - M n - 1) n = n / 2 - M n + M n / 4 := by
  filter_upwards [four_stability hd hl hu hc hlim, eventually_ge_atTop 100000,
    hlim.eventually (lt_mem_nhds hl), hlim.eventually (gt_mem_nhds hu)] with n h hn hlo hhi
  intro hdn h4
  have h2 : 2 ∣ n := (by decide : 2 ∣ 6).trans (hd.trans hdn)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [lt_div_iff₀ hn'] at hlo
  rw [div_lt_iff₀ hn'] at hhi
  have hL : n ≤ 4 * M n := by exact_mod_cast (show (n : ℝ) ≤ 4 * M n by linarith)
  have hH : 20 * M n ≤ 9 * n := by exact_mod_cast (show 20 * (M n : ℝ) ≤ 9 * n by linarith)
  constructor
  · have hw := signed_residue_lower (N := M n) (by decide : 2 ≤ 4) h4 (by omega)
    refine le_antisymm (intervalMaximumSize_le ?_) (by omega)
    intro A hA ha
    by_contra! hbad
    exact hbad.not_ge (four_upper h2 h4 hL hH hA ha (h hdn h4 A hA ha (by omega)))
  · refine le_antisymm (intervalMaximumSize_le ?_) (outer_witness h4 (by omega))
    intro A hA ha
    by_contra! hbad
    have hp := outer_pairs (N := M n) (by omega) hA ha
    have hav : Avoids (A ∩ Icc 1 (M n)) n := fun B hB =>
      ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans inter_subset_left))
    exact hbad.not_ge (four_upper_high h2 h4 hL hH hA ha
      (h hdn h4 _ inter_subset_right hav (by omega)))

/-- A fixed floor cutoff and its reflection can have different prefixes. -/
theorem four_real_of_control {d : ℕ} {s : ℝ} (hd : 6 ∣ d)
    (hl : 1 / 4 < s) (hu : s < 9 / 20) (hc : FourControl d s) :
    ∀ᶠ n in atTop, d ∣ n → ¬ 4 ∣ n →
      maximumSizeReal s n = ⌊s * n⌋₊ / 4 + 2 ∧
      let N := n - ⌊(1 - s) * n⌋₊ - 1
      maximumSizeReal (1 - s) n = n / 2 - N + N / 4 := by
  let N (n : ℕ) := n - ⌊(1 - s) * n⌋₊ - 1
  have hM : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) atTop (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le le_rfl
      (Eventually.of_forall (Shared.abs_floor_sub_le (by linarith)))
  have hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
    refine Eventually.of_forall fun n => ?_
    simpa only [N, sub_sub_cancel] using
      Shared.abs_reflectedCutoff_sub_le (by linarith : 0 ≤ 1 - s) (by linarith) n
  filter_upwards [four_exact_of_control hd hl hu hc hM, four_exact_of_control hd hl hu hc hN,
    eventually_gt_atTop 0] with n hlow hhigh hn
  intro hdn h4
  have hf := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ 1 - s) (Nat.cast_nonneg n))
  have he : ⌊(1 - s) * n⌋₊ < n := by
    exact_mod_cast (show (⌊(1 - s) * n⌋₊ : ℝ) < n by
      linarith [mul_pos (show 0 < s by linarith) (show (0 : ℝ) < n by exact_mod_cast hn)])
  have hh := (hhigh hdn h4).2
  rw [show n - N n - 1 = ⌊(1 - s) * n⌋₊ by unfold N; omega] at hh
  exact ⟨(hlow hdn h4).1, hh⟩

theorem four_real {s : ℝ} (hl : 1 / 3 < s) (hu : s < 2 / 5) :
    ∀ᶠ n in atTop, 30 ∣ n → ¬ 4 ∣ n →
      maximumSizeReal s n = ⌊s * n⌋₊ / 4 + 2 ∧
      let N := n - ⌊(1 - s) * n⌋₊ - 1
      maximumSizeReal (1 - s) n = n / 2 - N + N / 4 :=
  four_real_of_control (by decide) (by linarith) (by linarith) (four_control hl hu)

end Erdos361.Reciprocal
