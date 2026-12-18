module

public import Erdos361.Exact.TwoBandDensity
import all Erdos361.Exact.ElevenSideTransferStable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Transferring the terminal profiles above two sevenths -/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

/-- In both columns the competing set leaves a prefix within one site
of the limiting mass. The two extra profiles can occur only at the
respective terminal cutoffs. -/
theorem two_band_stable {s B : ℝ} (hl : 2 / 7 < s) (hu : s ≤ B)
    (hc : TwoBandProfile s B) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 420 ∣ n →
      ((B = 83 / 280 ∧ ¬ 11 ∣ n) ∨ (B = 921 / 3080 ∧ 11 ∣ n)) →
      ∀ A ⊆ Icc 1 (M n), Avoids A n → 3 * n ≤ 56 * (A.card + 1) →
        TwoBandDense s (M n) n A := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | 420 ∣ n ∧
    ((B = 83 / 280 ∧ ¬ 11 ∣ n) ∨ (B = 921 / 3080 ∧ 11 ∣ n)) ∧
    ∃ A ⊆ Icc 1 (M n), Avoids A n ∧ 3 * n ≤ 56 * (A.card + 1) ∧
      ¬ TwoBandDense s (M n) n A}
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
  have he : (B = 83 / 280 ∧ ∀ᶠ n in U, ¬ 11 ∣ n) ∨
      (B = 921 / 3080 ∧ ∀ᶠ n in U, 11 ∣ n) := by
    by_cases hb : B = 83 / 280
    · exact Or.inl ⟨hb, hG.mono fun _ h =>
        (h.2.1.resolve_right fun ht => by linarith [ht.1]).2⟩
    have ht := hG.mono fun _ h => h.2.1.resolve_left (fun ht => hb ht.1)
    exact Or.inr ⟨ht.exists.choose_spec.1, ht.mono fun _ h => h.2⟩
  have hlt : s < 1 := by rcases he with h | h <;> linarith [h.1]
  choose! A hA hav hs hbad using fun n (h : n ∈ G) => h.2.2
  have hpos := hU (eventually_gt_atTop 0)
  have hlim := hM.mono_left hU
  have hgood : ∀ᶠ n in U, M n ≤ n ∧ A n ⊆ Icc 1 (M n) ∧ Avoids (A n) n := by
    filter_upwards [hG, hpos, hlim.eventually (gt_mem_nhds hlt)] with n hg hn h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by exact_mod_cast ((div_lt_one hn').mp h).le, hA n hg, hav n hg⟩
  let f (n : ℕ) := (3 : ℝ) / 56 - 1 / n
  have hf : Tendsto f U (𝓝 (3 / 56)) := by
    have hone := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hU
    simpa only [sub_zero] using hone.const_sub (3 / 56)
  have hsize : ∀ᶠ n in U, f n ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hG, hpos] with n hg hn
    have h : 3 * (n : ℝ) ≤ 56 * ((A n).card + 1 : ℝ) := by exact_mod_cast hs n hg
    unfold f
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (Nat.cast_pos.mpr hn)]
    linarith
  obtain ⟨S, T, P, a, hP, ha, hlo, hx, hT, hloss⟩ :=
    exists_core_profile hU hgood hlim (by norm_num) hf hsize
  obtain ⟨hm, hc⟩ := hc hP ((hG.mono fun _ h => h.1).and hx) ha he hlo
  have hband (j : ℕ) (hj : 7 ≤ j)
      (hfull : P (1 / j) - P (1 / (j + 1)) = 1 / j - 1 / (j + 1)) :
      ∀ᶠ n in U, 10 ^ 12 * (Ioc (n / (j + 1)) (n / j) \ A n).card ≤ n := by
    have h₀ : Tendsto (fun n : ℕ => ((n / (j + 1) : ℕ) : ℝ) / n) U (𝓝 (1 / (j + 1))) := by
      simpa using (final_ratio_limit (i := 1) (j := j + 1) (by omega)).mono_left hU
    have h₁ : Tendsto (fun n : ℕ => ((n / j : ℕ) : ℝ) / n) U (𝓝 (1 / j)) := by
      simpa using (final_ratio_limit (i := 1) (j := j) (by omega)).mono_left hU
    have hs : (1 : ℝ) / j < s := by
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 7)
        (show (7 : ℝ) ≤ j by exact_mod_cast hj)
      linarith
    have hcut : ∀ᶠ n in U, n / (j + 1) ≤ n / j ∧ n / j ≤ M n := by
      filter_upwards [hpos, h₁.eventually_lt hlim hs] with n hn h
      rw [div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)] at h
      exact ⟨Nat.div_le_div_left (by omega) (by omega), Nat.cast_le.mp h.le⟩
    have ht := final_interval_transfer hP hm hlim hf hsize (hG.mono hA) hT hloss h₀ h₁ hcut hfull
    simpa only [Nat.add_zero, Nat.div_one] using
      eventual_linear_bound one_pos hU ht (10 ^ 12) 0
  rcases hc with h | ⟨hs, hb, μ, lam, hL, hμ⟩ | ⟨hs, hb, h⟩
  · obtain ⟨n, hg, hn⟩ := (hG.and (hband 7 (by decide) (by norm_num; linarith))).exists
    exact hbad n hg (Or.inl hn)
  · have ht := final_label_transfer hP hm (by linarith) hlim hf hsize (hG.mono hA) hT hloss hL hμ
    obtain ⟨n, hg, hn⟩ := (hG.and (eleven_side_margin hU (by linarith) hlim ht)).exists
    have hd := (hg.2.1.resolve_right fun h => by linarith [h.1]).2
    exact hbad n hg (Or.inr (Or.inl ⟨hs, hd, by
      simpa only [ite_eq_left (show s < 3 / 10 by linarith)] using hn⟩))
  · obtain ⟨n, hg, hn⟩ := (hG.and (hband 10 (by decide) (by norm_num; linarith))).exists
    have hd := (hg.2.1.resolve_left fun h => by linarith [h.1]).2
    exact hbad n hg (Or.inr (Or.inr ⟨hs, hd, hn⟩))

end Erdos361.Reciprocal
