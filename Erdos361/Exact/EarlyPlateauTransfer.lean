module

public import Erdos361.Exact.EarlyPlateauData
import Erdos361.Exact.FinalTransfer
import Erdos361.UpperBound.Rows.Row16.Main
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Transfer on the first plateau through 31/120 -/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

/-- Both competing counts are valid on the same finite interval. -/
theorem early_plateau_room {s : ℝ} {M : ℕ → ℕ} (hl : 1 / 4 < s) (hu : s ≤ 31 / 120)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, n / 4 ≤ M n ∧ 10 * M n ≤ 3 * n := by
  filter_upwards [eventually_gt_atTop 0, hM.eventually (lt_mem_nhds hl),
    hM.eventually (gt_mem_nhds (show s < 3 / 10 by linarith))] with n hn hl' hu'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [lt_div_iff₀ hn'] at hl'
  rw [div_lt_iff₀ hn'] at hu'
  have h₁ : n ≤ 4 * M n := by exact_mod_cast (show (n : ℝ) ≤ 4 * M n by linarith)
  exact ⟨by omega, by exact_mod_cast (show 10 * (M n : ℝ) ≤ 3 * n by linarith)⟩

/-- At the endpoint a second possible shape consists of the multiples
of seven. Both alternatives transfer to the original prefix. -/
theorem early_plateau_stable {s : ℝ} (hl : 1 / 4 < s) (hu : s ≤ 31 / 120)
    (hc : ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
      StandingProfile U S P a → (∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n)) →
      P s = 1 / 20 → EarlyPlateauShape U S P s)
    {M : ℕ → ℕ} (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 60 ∣ n → ∀ A ⊆ Icc 1 (M n), Avoids A n →
      n / 20 ≤ A.card → EarlyPlateauDense s (M n) n A := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | 60 ∣ n ∧ ∃ A ⊆ Icc 1 (M n), Avoids A n ∧
    n / 20 ≤ A.card ∧ ¬ EarlyPlateauDense s (M n) n A}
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
  have hlim := hM.mono_left hU
  have hroom : ∀ᶠ n in U, n / 4 ≤ M n ∧ 10 * M n ≤ 3 * n :=
    hU (early_plateau_room hl hu hM)
  have hgood : ∀ᶠ n in U, M n ≤ n ∧ A n ⊆ Icc 1 (M n) ∧ Avoids (A n) n := by
    filter_upwards [hG, hroom] with n hg hr
    exact ⟨by omega, hA n hg, hav n hg⟩
  have hratio (i : ℕ) (hi : 0 < i) :
      Tendsto (fun n => ((n / i : ℕ) : ℝ) / n) U (𝓝 (1 / (i : ℝ))) := by
    simpa using (final_ratio_limit (i := 1) hi).mono_left hU
  have hf := hratio 20 (by decide)
  push_cast at hf
  have hsize : ∀ᶠ n in U, ((n / 20 : ℕ) : ℝ) / n ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hG] with n hg
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hs n hg)) (Nat.cast_nonneg _)
  obtain ⟨S, B, P, a, hP, ha, hlo, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood hlim (by linarith) hf hsize
  have hd := (hG.mono fun _ h => h.1).and hx
  have hm : P s = 1 / 20 := by
    have has : a ≤ s := by
      by_contra! h
      rw [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale s h.le] at hlo
      norm_num at hlo
    have hb := (Row16.scaled_all (le_refl (31 / 120 : ℝ)) (by norm_num)).profile_le hP hd
      ha (has.trans hu)
    linarith [Shared.profile_monotone hP.toIsProfile hu]
  rcases hc hP hd hm with h | ⟨he, μ, lam, hL, hfull⟩
  · have ht := final_interval_transfer hP hm hlim hf hsize (hG.mono hA) hB hloss
      (hratio 5 (by decide)) (hratio 4 (by decide)) (hroom.mono fun _ hr => by omega)
      (by norm_num; linarith)
    obtain ⟨n, hg, hn⟩ := (hG.and (eventual_linear_bound one_pos hU ht (10 ^ 9) 0)).exists
    exact hbad n hg (Or.inl (by simpa using hn))
  · have ht := final_label_transfer hP hm (by linarith) hlim hf hsize (hG.mono hA) hB hloss hL hfull
    obtain ⟨n, hg, hn⟩ := (hG.and (eventual_linear_bound one_pos hU ht 1000000 100000000)).exists
    exact hbad n hg (Or.inr ⟨he, by omega⟩)

end Erdos361.Reciprocal
