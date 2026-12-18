module

public import Erdos361.Exact.ElevenSideExactFinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Moving cutoffs and their two roundings

For the reflected column the prefix has length n minus the
reflected floor minus one. The limit is the same for both prefixes.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

theorem eleven_side_left_of_profile {s : ℝ} (hl : 83 / 280 < s) (hu : s < 3 / 10)
    (hc : ElevenSideLeft s) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 420 ∣ n ∧ ¬ 11 ∣ n →
      intervalMaximumSize (M n) n = finalRampCount 11 2 (M n) n + 4 ∧
      intervalMaximumSize (n - M n - 1) n = finalRampCount 11 7 (n - M n - 1) n + 4 := by
  have h := eleven_side_stable (j := 3) (k := 3) hl (by linarith)
    (Or.inl ⟨hu, rfl, rfl, hc⟩) hM
  filter_upwards [h, eventually_ge_atTop 1000000,
    hM.eventually (lt_mem_nhds (show 295 / 1000 < s by linarith)),
    hM.eventually (gt_mem_nhds hu)] with n h hn hlo hhi
  intro hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [lt_div_iff₀ hn'] at hlo
  rw [div_lt_iff₀ hn'] at hhi
  apply eleven_side_finite_left hu hd.1 hd.2 hn _ _ (h hd.1)
  · exact_mod_cast (show 295 * (n : ℝ) ≤ 1000 * M n by linarith)
  · exact_mod_cast (show 10 * (M n : ℝ) < 3 * n by linarith)

theorem eleven_side_right_of_profile {s : ℝ} (hl : 3 / 10 < s) (hu : s < 43 / 140)
    (hc : ElevenSideRight s) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 420 ∣ n ∧ ¬ 11 ∣ n →
      intervalMaximumSize (M n) n = finalRampCount 11 3 (M n) n + 3 ∧
      intervalMaximumSize (n - M n - 1) n = finalRampCount 11 6 (n - M n - 1) n + 4 := by
  have h := eleven_side_stable (j := 4) (k := 6) (by linarith) hu.le
    (Or.inr ⟨hl, rfl, rfl, hc⟩) hM
  filter_upwards [h, eventually_ge_atTop 1000000,
    hM.eventually (lt_mem_nhds hl),
    hM.eventually (gt_mem_nhds (show s < 308 / 1000 by linarith))] with n h hn hlo hhi
  intro hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [lt_div_iff₀ hn'] at hlo
  rw [div_lt_iff₀ hn'] at hhi
  apply eleven_side_finite_right hl hu hd.1 hd.2 hn _ _ (h hd.1)
  · exact_mod_cast (show 3 * (n : ℝ) < 10 * M n by linarith)
  · exact_mod_cast (show 1000 * (M n : ℝ) ≤ 308 * n by linarith)

theorem eleven_side_join_of_profile (hc : ElevenSideRight (43 / 140)) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (43 / 140))) :
    ∀ᶠ n in atTop, 420 ∣ n →
      let N := M n
      let low := N - n / 4 + 2 + triangularInverse (n - 3 * N + 2)
      let high := n / 4 + 1
      intervalMaximumSize N n =
        (if 11 ∣ n then low else max (finalRampCount 11 3 N n + 3) low) ∧
      intervalMaximumSize (n - N - 1) n =
        (if 11 ∣ n then high else max (finalRampCount 11 6 (n - N - 1) n + 4) high) := by
  have h := eleven_side_stable (j := 4) (k := 6) (by norm_num) le_rfl
    (Or.inr ⟨by norm_num, rfl, rfl, hc⟩) hM
  filter_upwards [h, eventually_ge_atTop 1000000,
    hM.eventually (lt_mem_nhds (by norm_num : (305 : ℝ) / 1000 < 43 / 140)),
    hM.eventually (gt_mem_nhds (by norm_num : (43 : ℝ) / 140 < 308 / 1000))] with n h hn hl hu
  intro hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [lt_div_iff₀ hn'] at hl
  rw [div_lt_iff₀ hn'] at hu
  apply eleven_side_finite_join hd hn _ _ (h hd)
  · exact_mod_cast (show 305 * (n : ℝ) ≤ 1000 * M n by linarith)
  · exact_mod_cast (show 1000 * (M n : ℝ) ≤ 308 * n by linarith)

/-- Specialize a pair of moving formulas independently at the two real floors. -/
theorem eleven_side_fixed {s : ℝ} (h₀ : 0 < s) (h₁ : s ≤ 1)
    (P : ℕ → Prop) (F G : ℕ → ℕ → ℕ)
    (h : ∀ M : ℕ → ℕ, Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s) →
      ∀ᶠ n in atTop, P n →
        intervalMaximumSize (M n) n = F (M n) n ∧
        intervalMaximumSize (n - M n - 1) n = G (n - M n - 1) n) :
    ∀ᶠ n in atTop, P n →
      maximumSizeReal s n = F ⌊s * n⌋₊ n ∧
      maximumSizeReal (1 - s) n = G ⌊(1 - s) * n⌋₊ n := by
  have hM : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) atTop (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le le_rfl (Eventually.of_forall (Shared.abs_floor_sub_le h₀.le))
  let N (n : ℕ) := n - ⌊(1 - s) * n⌋₊ - 1
  have hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
    refine Eventually.of_forall fun n => ?_
    simpa only [sub_sub_cancel] using
      Shared.abs_reflectedCutoff_sub_le (show 0 ≤ 1 - s by linarith) (by linarith) n
  filter_upwards [h (fun n => ⌊s * n⌋₊) hM, h N hN, eventually_gt_atTop 0] with n hm hn hn0
  intro hd
  have hlt : ⌊(1 - s) * n⌋₊ < n := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    exact (Nat.floor_lt' hn0.ne').mpr
      (by simpa using mul_lt_mul_of_pos_right (show 1 - s < 1 by linarith) hn')
  have he := (hn hd).2
  rw [show n - N n - 1 = ⌊(1 - s) * n⌋₊ by unfold N; omega] at he
  exact ⟨(hm hd).1, he⟩

end Erdos361.Reciprocal
