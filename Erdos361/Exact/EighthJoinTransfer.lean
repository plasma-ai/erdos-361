module

public import Erdos361.Exact.EighthJoinData
import Erdos361.Exact.FinalTransfer
import Erdos361.UpperBound.Rows.Row4.Reduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Transferring the four alternatives at 23/60 -/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

/-- The open interval used by the finite bounds contains every
sequence of cutoffs converging to the switch. -/
theorem eighth_join_room {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (23 / 60))) :
    ∀ᶠ n in atTop, 382 * n ≤ 1000 * M n ∧ 1000 * M n ≤ 384 * n := by
  filter_upwards [eventually_gt_atTop 0,
    hM.eventually (lt_mem_nhds (by norm_num : (382 : ℝ) / 1000 < 23 / 60)),
    hM.eventually (gt_mem_nhds (by norm_num : (23 : ℝ) / 60 < 384 / 1000))] with n hn hl hu
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [lt_div_iff₀ hn'] at hl
  rw [div_lt_iff₀ hn'] at hu
  constructor
  · exact_mod_cast (show 382 * (n : ℝ) ≤ 1000 * M n by linarith)
  · exact_mod_cast (show 1000 * (M n : ℝ) ≤ 384 * n by linarith)

/-- Every competitive prefix at the switch misses a sublinear number
of sites in one of three intervals or in the zero class modulo thirteen. -/
theorem eighth_join_stable
    (hc : ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
      EighthJoinData U S P a → EighthJoinShape U S P)
    {M : ℕ → ℕ} (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (23 / 60))) (K : ℕ) :
    ∀ᶠ n in atTop, 4620 ∣ n → ∀ A ⊆ Icc 1 (M n), Avoids A n →
      n / 12 ≤ A.card → EighthJoinDense K (M n) n A := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | 4620 ∣ n ∧ ∃ A ⊆ Icc 1 (M n), Avoids A n ∧
    n / 12 ≤ A.card ∧ ¬ EighthJoinDense K (M n) n A}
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
  have hroom : ∀ᶠ n in U, 382 * n ≤ 1000 * M n ∧ 1000 * M n ≤ 384 * n :=
    hU (eighth_join_room hM)
  have hgood : ∀ᶠ n in U, M n ≤ n ∧ A n ⊆ Icc 1 (M n) ∧ Avoids (A n) n := by
    filter_upwards [hG, hroom] with n hg hr
    exact ⟨by omega, hA n hg, hav n hg⟩
  have hratio (i : ℕ) (hi : 0 < i) :
      Tendsto (fun n => ((n / i : ℕ) : ℝ) / n) U (𝓝 (1 / (i : ℝ))) := by
    simpa using (final_ratio_limit (i := 1) hi).mono_left hU
  have hf := hratio 12 (by decide)
  push_cast at hf
  have hsize : ∀ᶠ n in U, ((n / 12 : ℕ) : ℝ) / n ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hG] with n hg
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hs n hg)) (Nat.cast_nonneg _)
  obtain ⟨S, B, P, a, hP, ha, hlo, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood hlim (by norm_num) hf hsize
  have hd : ∀ᶠ n in U, 4620 ∣ n := hG.mono fun _ h => h.1
  have hm : P (23 / 60) = 1 / 12 := by
    have hb := Shared.profileLeOfThreshold (U : Filter ℕ) S P 4620 (23 / 60) _
      hP.toIsProfile (by norm_num) (hd.and hP.omits)
      (Row4.holds (23 / 60) (by norm_num) (by norm_num))
    exact le_antisymm (by norm_num at hb; exact hb) hlo
  rcases hc ⟨hP, hd.and hx, ha, hm⟩ with (h | h) | h | ⟨h13, μ, lam, hL, he⟩
  · have ht := final_interval_transfer hP hm hlim hf hsize (hG.mono hA) hB hloss
      (hratio 4 (by decide)) (hratio 3 (by decide)) (hroom.mono fun _ hr => by omega)
      (by norm_num; linarith)
    obtain ⟨n, hg, hn⟩ := (hG.and (eventual_linear_bound one_pos hU ht K 0)).exists
    exact hbad n hg (Or.inl (by simpa using hn))
  · have ht := final_interval_transfer hP hm hlim hf hsize (hG.mono hA) hB hloss
      (hratio 9 (by decide)) (hratio 8 (by decide)) (hroom.mono fun _ hr => by omega)
      (by norm_num; linarith)
    obtain ⟨n, hg, hn⟩ := (hG.and (eventual_linear_bound one_pos hU ht K 0)).exists
    exact hbad n hg (Or.inr (Or.inl (by simpa using hn)))
  · have ht := final_interval_transfer hP hm hlim hf hsize (hG.mono hA) hB hloss
      (hratio 6 (by decide)) (hratio 5 (by decide)) (hroom.mono fun _ hr => by omega)
      (by norm_num; linarith)
    obtain ⟨n, hg, hn⟩ := (hG.and (eventual_linear_bound one_pos hU ht K 0)).exists
    exact hbad n hg (Or.inr (Or.inr (Or.inl (by simpa using hn))))
  · have ht := final_label_transfer hP hm (by norm_num) hlim hf hsize (hG.mono hA) hB hloss hL he
    obtain ⟨n, hg, hn13, hn⟩ := (hG.and (h13.and (eventual_linear_bound one_pos hU ht K 0))).exists
    exact hbad n hg (Or.inr (Or.inr (Or.inr ⟨hn13, by simpa using hn⟩)))

end Erdos361.Reciprocal
