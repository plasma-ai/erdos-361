module

public import Erdos361.Exact.TenSideExactFinite
import Erdos361.Exact.TenSideTransferStable
import Mathlib.Tactic.Linarith

/-! # Moving endpoints between three tenths and eleven thirty-sixths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

private theorem ten_side_range {s : ℝ} (hl : 3 / 10 < s) (hu : s < 11 / 36)
    {M : ℕ → ℕ} (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 10 ^ 18 ≤ n ∧ 3 * n ≤ 10 * M n ∧ 110 * M n ≤ 34 * n ∧
      (67 / 220 ≤ s → 304 * n ≤ 1000 * M n) := by
  have hi : ∀ᶠ n in atTop, 67 / 220 ≤ s → 304 / 1000 < (M n : ℝ) / n := by
    by_cases hs : 67 / 220 ≤ s
    · exact (hM.eventually (lt_mem_nhds (show 304 / 1000 < s by linarith))).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hs h).elim
  filter_upwards [eventually_ge_atTop (10 ^ 18), hM.eventually (lt_mem_nhds hl),
    hM.eventually (gt_mem_nhds hu), hi] with n hn h₁ h₂ h₃
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [lt_div_iff₀ hn'] at h₁
  rw [div_lt_iff₀ hn'] at h₂
  refine ⟨hn, ?_, ?_, ?_⟩
  · exact_mod_cast (show 3 * (n : ℝ) ≤ 10 * M n by linarith)
  · exact_mod_cast (show 110 * (M n : ℝ) ≤ 34 * n by linarith)
  · intro hs
    exact_mod_cast (show 304 * (n : ℝ) ≤ 1000 * M n by linarith [(lt_div_iff₀ hn').mp (h₃ hs)])

theorem ten_side_free_of_profile {s : ℝ} (hl : 3 / 10 < s) (hu : s < 11 / 36)
    (hc : TenSideFree s) {M : ℕ → ℕ} (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 4620 ∣ n ∧ ¬ 13 ∣ n →
      intervalMaximumSize (M n) n =
        tenSideChoose s (133 / 440) (3 * n / 55 + 5) (finalRampCount 13 3 (M n) n + 4) ∧
      intervalMaximumSize (n - M n - 1) n =
        tenSideChoose s (133 / 440) (n / 2 - M n + 3 * n / 55 + 1)
          (finalRampCount 13 8 (n - M n - 1) n + 5) := by
  have hs := ten_side_stable (d := 4620) (l := 133 / 440) hl hu (Or.inl ⟨rfl, rfl, hc⟩) hM
  filter_upwards [hs, ten_side_range hl hu hM] with n hstab hn
  intro hd
  exact ten_side_finite_free hd.1 hd.2 hn.1 hn.2.1 hn.2.2.1 (hstab hd.1)

theorem ten_side_div_of_profile {s : ℝ} (hl : 3 / 10 < s) (hu : s < 11 / 36)
    (hc : TenSideDiv s) {M : ℕ → ℕ} (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 60060 ∣ n →
      intervalMaximumSize (M n) n =
        tenSideChoose s (67 / 220) (3 * n / 55 + 5)
          (M n - n / 4 + 2 + triangularInverse (n - 3 * M n + 2)) ∧
      intervalMaximumSize (n - M n - 1) n =
        tenSideChoose s (67 / 220) (n / 2 - M n + 3 * n / 55 + 1) (n / 4 + 1) := by
  have hs := ten_side_stable (d := 60060) (l := 67 / 220) hl hu (Or.inr ⟨rfl, rfl, hc⟩) hM
  filter_upwards [hs, ten_side_range hl hu hM] with n hstab hn
  intro hd
  exact ten_side_finite_div hd hn.1 hn.2.1 hn.2.2.1 hn.2.2.2 (hstab hd)

end Erdos361.Reciprocal
