module

public import Erdos361.Exact.SevenMore
public import Erdos361.Exact.SevenRightData
import Erdos361.Exact.FinalTransfer
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Stability on the order-seven ramp from thirteen thirty-sixths

The progression count forces equality in the limiting bound.
At the left endpoint the full interval from one quarter to one
third can also attain that bound.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

/-- Enough sites to attain the order-seven count up to its bounded
rounding loss force one of the two density conditions. -/
theorem seven_right_stable {s : ℝ} (hl : 13 / 36 ≤ s) (hu : s < 2 / 5)
    (hc : ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
      SevenRightData U S P a s → SevenRightShape U S P s) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 60 ∣ n → ∀ A ⊆ Icc 1 (M n), Avoids A n →
      sevenMoreCount (M n) n ≤ A.card →
      1000000 * ((multiplesInInterval (M n) 7 \ A).card + 100) ≤ n ∨
        (s = 13 / 36 ∧ 1000000 * (Ioc (n / 4) (n / 3) \ A).card ≤ n) := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | 60 ∣ n ∧ ∃ A ⊆ Icc 1 (M n), Avoids A n ∧
    sevenMoreCount (M n) n ≤ A.card ∧
    n < 1000000 * ((multiplesInInterval (M n) 7 \ A).card + 100) ∧
    (s = 13 / 36 → n < 1000000 * (Ioc (n / 4) (n / 3) \ A).card)}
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
  let f (n : ℕ) := (3 * ((M n : ℝ) / n) - 1 / 2 - 18 / n) / 7
  have hf : Tendsto f U (𝓝 ((3 * s - 1 / 2) / 7)) := by
    simpa only [sub_zero] using (((hlim.const_mul 3).sub_const (1 / 2)).sub
      ((tendsto_const_div_atTop_nhds_zero_nat (18 : ℝ)).mono_left hU)).div_const 7
  have hsize : ∀ᶠ n in U, f n ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hG, hpos] with n hg hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h := hs n hg
    unfold sevenMoreCount at h
    have hle : 6 * M n ≤ 14 * (A n).card + n + 36 := by omega
    unfold f
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 7), mul_comm _ 7, ← mul_le_mul_iff_left₀ hn']
    simp only [mul_assoc, sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith [show 6 * (M n : ℝ) ≤ 14 * (A n).card + n + 36 by exact_mod_cast hle]
  obtain ⟨S, B, P, a, hP, ha, hlo, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood hlim (by linarith) hf hsize
  have hd := (hG.mono fun _ h => h.1).and hx
  have hm : P s = (3 * s - 1 / 2) / 7 := by
    have hle : a ≤ s := by
      by_contra! h
      linarith [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ h.le]
    linarith [(Row17.scaled_all hl hu.le).profile_le hP hd ha hle]
  rcases hc ⟨hP, hd, ha, hl, hu, hm⟩ with ⟨he, hfull⟩ | ⟨μ, lam, hL, he⟩
  · have hcut : ∀ᶠ n in U, n / 4 ≤ n / 3 ∧ n / 3 ≤ M n := by
      filter_upwards [hpos, hlim.eventually (lt_mem_nhds (by linarith : 1 / 3 < s))]
        with n hn h
      rw [lt_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)] at h
      have : n ≤ 3 * M n := by exact_mod_cast (show (n : ℝ) ≤ 3 * M n by linarith)
      omega
    have hratio (i : ℕ) (hi : 0 < i) :
        Tendsto (fun n : ℕ => ((n / i : ℕ) : ℝ) / n) U (𝓝 (1 / (i : ℝ))) := by
      simpa using (final_ratio_limit (i := 1) hi).mono_left hU
    have ht := final_interval_transfer hP hm hlim hf hsize (hG.mono hA) hB hloss
      (hratio 4 (by decide)) (hratio 3 (by decide)) hcut (by norm_num; linarith)
    obtain ⟨n, hg, h⟩ := (hG.and (eventual_linear_bound one_pos hU ht 1000000 0)).exists
    exact ((hbad n hg).2 he).not_ge (by simpa using h)
  · have ht := final_label_transfer hP hm (by linarith) hlim hf hsize
      (hG.mono hA) hB hloss hL he
    obtain ⟨n, hg, h⟩ := (hG.and (eventual_linear_bound one_pos hU ht 1000000
      (1000000 * 100))).exists
    exact (hbad n hg).1.not_ge (by simpa [Nat.mul_add] using h)

end Erdos361.Reciprocal
