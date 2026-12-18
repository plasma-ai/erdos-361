module

public import Erdos361.Exact.FifthRiseData
public import Erdos361.Exact.FinalTransfer
import Erdos361.Exact.FifthRiseProfile
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Stability on the rise to two fifths

At a moving cutoff the competitive size is the cutoff itself minus
three tenths of the target. Equality of the profile at this density
transfers the full first band back to the original prefix.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

theorem fifth_rise_room {s : ℝ} (hl : 23 / 60 < s) (hu : s < 2 / 5) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 3 * n ≤ 8 * M n ∧ 5 * M n + 20 ≤ 2 * n := by
  have h := hM.add (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ))
  rw [add_zero] at h
  filter_upwards [eventually_gt_atTop 0, hM.eventually (lt_mem_nhds hl),
    h.eventually (gt_mem_nhds hu)] with n hn hlo hhi
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [lt_div_iff₀ hn'] at hlo
  rw [← add_div, div_lt_iff₀ hn'] at hhi
  constructor
  · exact_mod_cast (show 3 * (n : ℝ) ≤ 8 * M n by linarith)
  · exact_mod_cast (show 5 * (M n : ℝ) + 20 ≤ 2 * n by linarith)

/-- The first band misses a sublinear number of sites in every
competitive prefix. -/
theorem fifth_rise_stable {s : ℝ} (hl : 23 / 60 < s) (hu : s < 2 / 5)
    {M : ℕ → ℕ} (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) (K : ℕ) :
    ∀ᶠ n in atTop, FifthRiseRange s n → ∀ A ⊆ Icc 1 (M n), Avoids A n →
      M n - 3 * n / 10 ≤ A.card → K * (Ioc (n / 6) (n / 5) \ A).card ≤ n := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | FifthRiseRange s n ∧ ∃ A ⊆ Icc 1 (M n), Avoids A n ∧
    M n - 3 * n / 10 ≤ A.card ∧ n < K * (Ioc (n / 6) (n / 5) \ A).card}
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
  have hroom : ∀ᶠ n in U, 3 * n ≤ 8 * M n ∧ 5 * M n + 20 ≤ 2 * n :=
    hU (fifth_rise_room hl hu hM)
  have hgood : ∀ᶠ n in U, M n ≤ n ∧ A n ⊆ Icc 1 (M n) ∧ Avoids (A n) n := by
    filter_upwards [hG, hroom] with n hg hr
    exact ⟨by omega, hA n hg, hav n hg⟩
  have hf := hlim.sub ((final_ratio_limit (i := 3) (j := 10) (by decide)).mono_left hU)
  push_cast at hf
  have hsize : ∀ᶠ n in U,
      (M n : ℝ) / n - ((3 * n / 10 : ℕ) : ℝ) / n ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hG] with n hg
    rw [← sub_div]
    refine div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr ?_) (Nat.cast_nonneg _)
    exact_mod_cast Nat.sub_le_iff_le_add.mp (hs n hg)
  obtain ⟨S, B, P, a, hP, _, hlo, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood hlim (by linarith) hf hsize
  have hd := (hG.mono fun _ h => h.1).and hx
  obtain ⟨hm, hfull⟩ := fifth_rise_profile hl hu hP hd hlo
  have hratio (i : ℕ) (hi : 0 < i) :
      Tendsto (fun n : ℕ => ((n / i : ℕ) : ℝ) / n) U (𝓝 (1 / (i : ℝ))) := by
    simpa using (final_ratio_limit (i := 1) hi).mono_left hU
  have ht := final_interval_transfer hP hm hlim hf hsize (hG.mono hA) hB hloss
    (hratio 6 (by decide)) (hratio 5 (by decide)) (hroom.mono fun _ hr => by omega)
    (by norm_num; linarith)
  obtain ⟨n, hg, h⟩ := (hG.and (eventual_linear_bound one_pos hU ht K 0)).exists
  exact (hbad n hg).not_ge (by simpa using h)

end Erdos361.Reciprocal
