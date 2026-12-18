module

public import Erdos361.Exact.SevenMore
public import Erdos361.Exact.SevenProfileTransfer
import Erdos361.UpperBound.Rows.Row14.Main
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Stability on the order-seven ramp

The strict progression count has bounded rounding loss. Any prefix
reaching it therefore attains the profile bound in the limit. A full
zero class rules out a positive fraction of missing multiples of seven.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

/-- The zero class is full at equality in the order-seven bound. -/
def SevenRampProfile (s : ℝ) : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n)) →
    0 ≤ a → P s = (3 * s - 1 / 2) / 7 →
    ∃ μ lam : ZMod 7 → ℝ, LabelProfile U S s 7 μ lam ∧ μ 0 = s

theorem seven_ramp_stable {s : ℝ} (hl : 2 / 5 < s) (hu : s < 11 / 24)
    (hc : SevenRampProfile s) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 30 ∣ n → ∀ A ⊆ Icc 1 (M n), Avoids A n →
      sevenMoreCount (M n) n ≤ A.card →
      1000000 * ((multiplesInInterval (M n) 7 \ A).card + 100) ≤ n := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | 30 ∣ n ∧ ∃ A ⊆ Icc 1 (M n), Avoids A n ∧
    sevenMoreCount (M n) n ≤ A.card ∧
    n < 1000000 * ((multiplesInInterval (M n) 7 \ A).card + 100)}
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
    linarith [(Row14.scaled_all hl.le hu.le).profile_le hP hd ha hle]
  obtain ⟨μ, lam, hL, he⟩ := hc hP hd ha hm
  exact he.not_lt (seven_transfer hP hm.le (by linarith) hlim hf hsize (hG.mono hA) hB hloss
    (hG.mono hbad) μ lam hL)

end Erdos361.Reciprocal
