module

public import Erdos361.Exact.FinalTransfer
public import Erdos361.Exact.FirstPlateauProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Transferring the first plateau to the finite prefix -/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

def FirstPlateauExclusion : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
      0 ≤ a → P (79 / 280) = 1 / 20 → 9 / 140 < a

theorem first_plateau_room {s : ℝ} (hl : 1 / 4 < s) (hu : s < 79 / 280) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, n / 4 ≤ M n ∧ 10 * M n ≤ 3 * n := by
  filter_upwards [eventually_gt_atTop 0, hM.eventually (lt_mem_nhds hl),
    hM.eventually (gt_mem_nhds hu)] with n hn hlo hhi
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [lt_div_iff₀ hn'] at hlo
  rw [div_lt_iff₀ hn'] at hhi
  have : n < 4 * M n := by exact_mod_cast (show (n : ℝ) < 4 * M n by linarith)
  exact ⟨by omega, by exact_mod_cast (show 10 * (M n : ℝ) ≤ 3 * n by linarith)⟩

/-- A prefix with at least one twentieth of the target in members
misses only a sublinear number of sites between a fifth and a quarter. -/
theorem first_plateau_stable {s : ℝ} (hl : 1 / 4 < s) (hu : s < 79 / 280)
    (hc : FirstPlateauExclusion) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) (K : ℕ) :
    ∀ᶠ n in atTop, 420 ∣ n → ∀ A ⊆ Icc 1 (M n), Avoids A n → n / 20 ≤ A.card →
      K * (Ioc (n / 5) (n / 4) \ A).card ≤ n := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | 420 ∣ n ∧ ∃ A ⊆ Icc 1 (M n), Avoids A n ∧
    n / 20 ≤ A.card ∧ n < K * (Ioc (n / 5) (n / 4) \ A).card}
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
  have hroom : ∀ᶠ n in U, n / 4 ≤ M n ∧ 10 * M n ≤ 3 * n := hU (first_plateau_room hl hu hM)
  have hgood : ∀ᶠ n in U, M n ≤ n ∧ A n ⊆ Icc 1 (M n) ∧ Avoids (A n) n := by
    filter_upwards [hG, hroom] with n hg hr
    exact ⟨by omega, hA n hg, hav n hg⟩
  have hratio (i : ℕ) (hi : 0 < i) :
      Tendsto (fun n : ℕ => ((n / i : ℕ) : ℝ) / n) U (𝓝 (1 / (i : ℝ))) := by
    simpa using (final_ratio_limit (i := 1) hi).mono_left hU
  have hf := hratio 20 (by decide)
  push_cast at hf
  have hsize : ∀ᶠ n in U, ((n / 20 : ℕ) : ℝ) / n ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hG] with n hg
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hs n hg)) (Nat.cast_nonneg _)
  obtain ⟨S, B, P, a, hP, ha, hlo, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood hlim (by norm_num) hf hsize
  have hd := (hG.mono fun _ h => h.1).and hx
  obtain ⟨hm, hb⟩ := first_plateau_mass hP hd hu.le hlo
  have hfull := first_plateau_profile hP hd hl hu (hc hP hd ha hb) hlo
  have ht := final_interval_transfer hP hm hlim hf hsize (hG.mono hA) hB hloss
    (hratio 5 (by decide)) (hratio 4 (by decide)) (hroom.mono fun _ hr => by omega)
    (by norm_num; linarith)
  obtain ⟨n, hg, h⟩ := (hG.and (eventual_linear_bound one_pos hU ht K 0)).exists
  exact (hbad n hg).not_ge (by simpa using h)

end Erdos361.Reciprocal
