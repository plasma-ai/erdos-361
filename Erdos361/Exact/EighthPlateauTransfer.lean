module

public import Erdos361.Exact.EighthPlateauData
public import Erdos361.Exact.FinalTransfer
import Erdos361.Exact.ZeroAffine
import Erdos361.UpperBound.Rows.Row4.Reduction
import Erdos361.UpperBound.Rows.Row22.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Transferring the two alternatives at and above three eighths

The upper bound at 91/240 extends to 23/60 when eleven divides
the target. Before the appropriate endpoint, a competitive set
leaves no mass in the intervening gap.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

open Shared

/-- The constant upper bound to the right rules out minimum scale
zero and supplies the positive gap needed for the label bounds. -/
private theorem eighth_plateau_data {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (h11 : ∀ᶠ n in U, s < 91 / 240 ∨ 11 ∣ n)
    (hl : 3 / 8 ≤ s) (hu : s < 23 / 60) (ha : 0 ≤ a) (hm : 1 / 12 ≤ P s) :
    EighthPlateauData U S P a s := by
  have hcap : ∃ B : ℝ, s < B ∧ P B ≤ 1 / 12 := by
    by_cases h : s < 91 / 240
    · have hrow := Row22.holds (91 / 240) (by norm_num) (by norm_num)
      have hb := profileLeOfThreshold (U : Filter ℕ) S P 420 (91 / 240) _
        hP.toIsProfile (by norm_num) ((hS.mono fun _ hn => hn.1).and hP.omits) hrow
      exact ⟨_, h, by norm_num at hb; exact hb⟩
    have hd : ∀ᶠ n in U, 4620 ∣ n := by
      filter_upwards [hS, h11] with n hn h'
      have := h'.resolve_left h
      omega
    have hrow := Row4.holds (23 / 60) (by norm_num) (by norm_num)
    have hb := profileLeOfThreshold (U : Filter ℕ) S P 4620 (23 / 60) _
      hP.toIsProfile (by norm_num) (hd.and hP.omits) hrow
    exact ⟨_, hu, by norm_num at hb; exact hb⟩
  obtain ⟨B, hB, hb⟩ := hcap
  have hle := profile_monotone hP.toIsProfile hB.le
  refine ⟨hP, hS, hl, hu, ?_, le_antisymm (hle.trans hb) hm, B, hB, le_antisymm hb (hm.trans hle)⟩
  rcases ha.eq_or_lt with rfl | h
  · have h := zero_affine_left (q := 0) (r := 1 / 12) hP (hS.mono fun _ hn => hn.2) hB
      (fun _ _ hv => by linarith [profile_monotone hP.toIsProfile hv]) (by linarith)
      (le_refl 0) (by linarith)
    linarith [profile_of_nonpos hP.toIsProfile (le_refl 0)]
  exact h

theorem eighth_plateau_room {s : ℝ} (hl : 3 / 8 ≤ s) (hu : s < 23 / 60) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, n / 3 < M n ∧ 5 * M n ≤ 2 * n := by
  filter_upwards [eventually_gt_atTop 0, hM.eventually (lt_mem_nhds (by linarith : 1 / 3 < s)),
    hM.eventually (gt_mem_nhds hu)] with n hn hlo hhi
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [lt_div_iff₀ hn'] at hlo
  rw [div_lt_iff₀ hn'] at hhi
  have : n < 3 * M n := by exact_mod_cast (show (n : ℝ) < 3 * M n by linarith)
  exact ⟨by omega, by exact_mod_cast (show 5 * (M n : ℝ) ≤ 2 * n by linarith)⟩

/-- Every competitive prefix has a sublinear number of holes in the
interval or in the first band of order eight. -/
theorem eighth_plateau_stable {s : ℝ} (hl : 3 / 8 ≤ s) (hu : s < 23 / 60)
    (hc : ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
      EighthPlateauData U S P a s → EighthPlateauShape P)
    {M : ℕ → ℕ} (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) (K : ℕ) :
    ∀ᶠ n in atTop, 420 ∣ n → (s < 91 / 240 ∨ 11 ∣ n) →
      ∀ A ⊆ Icc 1 (M n), Avoids A n → n / 12 ≤ A.card →
        K * (Ioc (n / 4) (n / 3) \ A).card ≤ n ∨ K * (Ioc (n / 9) (n / 8) \ A).card ≤ n := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | 420 ∣ n ∧ (s < 91 / 240 ∨ 11 ∣ n) ∧
    ∃ A ⊆ Icc 1 (M n), Avoids A n ∧ n / 12 ≤ A.card ∧
      n < K * (Ioc (n / 4) (n / 3) \ A).card ∧ n < K * (Ioc (n / 9) (n / 8) \ A).card}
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
  choose! A hA hav hs hbad using fun n (h : n ∈ G) => h.2.2
  have hlim := hM.mono_left hU
  have hroom : ∀ᶠ n in U, n / 3 < M n ∧ 5 * M n ≤ 2 * n := hU (eighth_plateau_room hl hu hM)
  have hgood : ∀ᶠ n in U, M n ≤ n ∧ A n ⊆ Icc 1 (M n) ∧ Avoids (A n) n := by
    filter_upwards [hG, hroom] with n hg hr
    exact ⟨by omega, hA n hg, hav n hg⟩
  have hratio (i : ℕ) (hi : 0 < i) :
      Tendsto (fun n : ℕ => ((n / i : ℕ) : ℝ) / n) U (𝓝 (1 / (i : ℝ))) := by
    simpa using (final_ratio_limit (i := 1) hi).mono_left hU
  have hf := hratio 12 (by decide)
  push_cast at hf
  have hsize : ∀ᶠ n in U, ((n / 12 : ℕ) : ℝ) / n ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hG] with n hg
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hs n hg)) (Nat.cast_nonneg _)
  obtain ⟨S, B, P, a, hP, ha, hlo, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood hlim (by norm_num) hf hsize
  have hd := (hG.mono fun _ h => h.1).and hx
  have D := eighth_plateau_data hP hd (hG.mono fun _ h => h.2.1) hl hu ha hlo
  rcases hc D with h | h
  · have ht := final_interval_transfer hP D.hm hlim hf hsize (hG.mono hA) hB hloss
      (hratio 4 (by decide)) (hratio 3 (by decide)) (hroom.mono fun _ hr => by omega)
      (by norm_num; linarith)
    obtain ⟨n, hg, hn⟩ := (hG.and (eventual_linear_bound one_pos hU ht K 0)).exists
    exact (hbad n hg).1.not_ge (by simpa using hn)
  · have ht := final_interval_transfer hP D.hm hlim hf hsize (hG.mono hA) hB hloss
      (hratio 9 (by decide)) (hratio 8 (by decide)) (hroom.mono fun _ hr => by omega)
      (by norm_num; linarith)
    obtain ⟨n, hg, hn⟩ := (hG.and (eventual_linear_bound one_pos hU ht K 0)).exists
    exact (hbad n hg).2.not_ge (by simpa using hn)

end Erdos361.Reciprocal
