module

public import Erdos361.Exact.TwoBandLeftDensity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Stability for the truncated second band -/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

/-- At two sevenths the moving cutoff can fall on either side of the
end of the second band. Truncate it there before passing to the limit. -/
theorem two_band_left_stable {s : ℝ} (hl : 79 / 280 ≤ s) (hu : s ≤ 2 / 7)
    (hc : TwoBandLeftControl s) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 420 ∣ n → ∀ A ⊆ Icc 1 (M n), Avoids A n →
      3 * (n / 7 - n / 8) ≤ A.card + (2 * (n / 7) - M n) → TwoBandLeftDense s n A := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | 420 ∣ n ∧ ∃ A ⊆ Icc 1 (M n), Avoids A n ∧
    3 * (n / 7 - n / 8) ≤ A.card + (2 * (n / 7) - M n) ∧ ¬ TwoBandLeftDense s n A}
  have hfreq : ∃ᶠ n in atTop, n ∈ G := by
    apply hfail.mono
    intro n h
    push Not at h
    exact h
  have : (atTop ⊓ 𝓟 G).NeBot := frequently_iff_neBot.mp hfreq
  let U := Ultrafilter.of (atTop ⊓ 𝓟 G)
  have hU : (U : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hG : ∀ᶠ n in (U : Filter ℕ), n ∈ G :=
    (Ultrafilter.of_le _).trans inf_le_right (mem_principal_self G)
  choose! A hA hav hs hbad using fun n (h : n ∈ G) => h.2
  have hpos := hU (eventually_gt_atTop 0)
  have hlim := hM.mono_left hU
  have hgood : ∀ᶠ n in U, M n ≤ n ∧ A n ⊆ Icc 1 (M n) ∧ Avoids (A n) n := by
    filter_upwards [hG, hpos, hlim.eventually (gt_mem_nhds (show s < 1 by linarith))]
      with n hg hn h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by exact_mod_cast ((div_lt_one hn').mp h).le, hA n hg, hav n hg⟩
  have h₇ : Tendsto (fun n : ℕ => ((n / 7 : ℕ) : ℝ) / n) U (𝓝 (1 / 7)) := by
    simpa using (final_ratio_limit (i := 1) (j := 7) (by decide)).mono_left hU
  have h₈ : Tendsto (fun n : ℕ => ((n / 8 : ℕ) : ℝ) / n) U (𝓝 (1 / 8)) := by
    simpa using (final_ratio_limit (i := 1) (j := 8) (by decide)).mono_left hU
  let f (n : ℕ) := min ((M n : ℝ) / n) (2 * (((n / 7 : ℕ) : ℝ) / n)) +
    ((n / 7 : ℕ) : ℝ) / n - 3 * (((n / 8 : ℕ) : ℝ) / n)
  have hf : Tendsto f U (𝓝 (s - 13 / 56)) := by
    have ht := ((hlim.min (h₇.const_mul 2)).add h₇).sub (h₈.const_mul 3)
    rw [min_eq_left (by linarith : s ≤ 2 * (1 / 7)),
      show s + 1 / 7 - 3 * (1 / 8) = s - 13 / 56 by ring] at ht
    exact ht
  have hsize : ∀ᶠ n in U, f n ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hG] with n hg
    have h : min (M n) (2 * (n / 7)) + n / 7 ≤ (A n).card + 3 * (n / 8) := by
      have := hs n hg
      omega
    unfold f
    rw [sub_le_iff_le_add, ← mul_div_assoc, ← mul_div_assoc,
      min_div_div_right (Nat.cast_nonneg n), ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
  obtain ⟨S, T, P, a, hP, ha, hlo, hx, hT, hloss⟩ :=
    exists_core_profile hU hgood hlim (by linarith) hf hsize
  obtain ⟨hm, hh⟩ := hc hP ((hG.mono fun _ h => h.1).and hx) ha hlo
  rcases hh with h | ⟨he, h⟩
  · have hcut : ∀ᶠ n in U, n / 8 ≤ n / 7 ∧ n / 7 ≤ M n := by
      filter_upwards [hpos, h₇.eventually_lt hlim (by linarith)] with n hn h
      rw [div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)] at h
      exact ⟨by omega, Nat.cast_le.mp h.le⟩
    have ht := final_interval_transfer hP hm hlim hf hsize (hG.mono hA) hT hloss h₈ h₇ hcut
      (by linarith)
    obtain ⟨n, hg, hn⟩ := (hG.and (eventual_linear_bound one_pos hU ht (10 ^ 12) 0)).exists
    exact hbad n hg (Or.inl (by simpa only [Nat.add_zero, Nat.div_one] using hn))
  · have h₄ : Tendsto (fun n : ℕ => ((n / 4 : ℕ) : ℝ) / n) U (𝓝 (1 / 4)) := by
      simpa using (final_ratio_limit (i := 1) (j := 4) (by decide)).mono_left hU
    have h₅ : Tendsto (fun n : ℕ => ((n / 5 : ℕ) : ℝ) / n) U (𝓝 (1 / 5)) := by
      simpa using (final_ratio_limit (i := 1) (j := 5) (by decide)).mono_left hU
    have hcut : ∀ᶠ n in U, n / 5 ≤ n / 4 ∧ n / 4 ≤ M n := by
      filter_upwards [hpos, h₄.eventually_lt hlim (by linarith)] with n hn h
      rw [div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)] at h
      exact ⟨by omega, Nat.cast_le.mp h.le⟩
    have ht := final_interval_transfer hP hm hlim hf hsize (hG.mono hA) hT hloss h₅ h₄ hcut
      (by linarith)
    obtain ⟨n, hg, hn⟩ := (hG.and (eventual_linear_bound one_pos hU ht (10 ^ 9) 0)).exists
    exact hbad n hg (Or.inr ⟨he, by simpa only [Nat.add_zero, Nat.div_one] using hn⟩)

end Erdos361.Reciprocal
