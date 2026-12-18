module

public import Erdos361.Exact.SevenProfileTransfer
import Erdos361.Exact.SevenProfileLarge
import Erdos361.Exact.SevenProfileMid
import Erdos361.Exact.SevenProfileRetained
import Erdos361.Exact.SevenProfileSat
import Erdos361.Exact.SevenProfileWindows
import Erdos361.UpperBound.Rows.Row16.Main
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Stability of the order-seven ramp at three tenths

A loss in the zero residue class makes the retained prefix too small.
The remaining windows must then give a saturated pair. The strict
saturated bound excludes every minimum scale up to 17/200, including
zero. The two-window and translated interval estimates cover larger
scales.
-/

@[expose] public section

open Filter Topology
open scoped Classical

namespace Erdos361.Reciprocal

/-- An extremal profile at three tenths fills the zero residue class. -/
theorem seven_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    (hx : ∀ᶠ n in U, 0 < leastPositive (S n)) (hd : ∀ᶠ n in U, 60 ∣ n)
    (hm : 13 / 210 ≤ P (3 / 10)) :
    ∃ μ lam : ZMod 7 → ℝ, LabelProfile U S (3 / 10) 7 μ lam ∧ μ 0 = 3 / 10 := by
  have hlarge := seven_large hP hx hd hm
  by_contra h
  have h7 : ∀ μ lam : ZMod 7 → ℝ, LabelProfile U S (3 / 10) 7 μ lam → μ 0 < 3 / 10 := by
    intro μ lam hL
    have hzero := labelMass_le_width (by decide : 0 < 7) hP (by norm_num) hL 0
    exact lt_of_le_of_ne (hzero.trans (max_le (by norm_num) (by linarith)))
      (fun heq => h ⟨μ, lam, hL, heq⟩)
  have hr (A : ℝ) := seven_retained (A := A) hP ha hx hd hm h7
  rcases le_total a (17 / 200) with hsmall | hmid
  · obtain ⟨e, b, C, he, ho, hen, hb, hc, hcard, hmiss, htgt, htail⟩ :=
      seven_windows hP hx hd hm hsmall hr
    exact hm.not_gt (seven_saturated hP hd ha hsmall he ho hen hb hc hcard hmiss htgt htail h7)
  · apply seven_mid hP hx hd hm hmid hlarge
    rcases le_total a (1 / 10) with hle | hge
    · linarith [hr (3 / 10 - 2 * a) (by linarith) (by linarith)]
    · rw [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (by linarith)]
      linarith

/-- For the two-label ramp, a profile bound and a full zero class
give the finite hole budget at moving endpoints. -/
theorem seven_stability_of_profile {M : ℕ → ℕ} {c : ℝ} (hl : 1 / 6 < c) (hu : c < 1)
    (hlim : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c))
    (hprofile : ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
      StandingProfile U S P a → 0 ≤ a → (∀ᶠ n in U, 0 < leastPositive (S n)) →
      (∀ᶠ n in U, 60 ∣ n) → (2 * c - 1 / 6) / 7 ≤ P c →
      P c ≤ (2 * c - 1 / 6) / 7 ∧
        ∃ μ lam : ZMod 7 → ℝ, LabelProfile U S c 7 μ lam ∧ μ 0 = c) :
    ∀ᶠ n in atTop, 60 ∣ n → ¬ 7 ∣ n → ∀ A ⊆ Finset.Icc 1 (M n), Avoids A n →
      M n / 7 + ((M n + n) / 7 - n / 6) ≤ A.card →
      1000000 * ((multiplesInInterval (M n) 7 \ A).card + 100) ≤ n := by
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | 60 ∣ n ∧ ∃ A ⊆ Finset.Icc 1 (M n), Avoids A n ∧
    M n / 7 + ((M n + n) / 7 - n / 6) ≤ A.card ∧
    n < 1000000 * ((multiplesInInterval (M n) 7 \ A).card + 100)}
  have hfreq : ∃ᶠ n in atTop, n ∈ G := by
    apply hfail.mono
    intro n h
    push Not at h
    exact ⟨h.1, h.2.2⟩
  have : (atTop ⊓ 𝓟 G).NeBot := frequently_iff_neBot.mp hfreq
  let U := Ultrafilter.of (atTop ⊓ 𝓟 G)
  have hU : (U : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hG : ∀ᶠ n in (U : Filter ℕ), n ∈ G :=
    (Ultrafilter.of_le _).trans inf_le_right (mem_principal_self G)
  choose! A hA hav hs hbad using fun n (h : n ∈ G) => h.2
  have hM := hlim.mono_left hU
  have hgood : ∀ᶠ n in U, M n ≤ n ∧ A n ⊆ Finset.Icc 1 (M n) ∧ Avoids (A n) n := by
    filter_upwards [hG, hM.eventually (gt_mem_nhds hu),
      hU (eventually_gt_atTop 0)] with n h ht hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hm : M n < n := by exact_mod_cast (div_lt_one hn').mp ht
    exact ⟨hm.le, hA n h, hav n h⟩
  let f (n : ℕ) := (2 * ((M n : ℝ) / n) - 1 / 6) / 7 - 2 / n
  have hf : Tendsto f U (𝓝 ((2 * c - 1 / 6) / 7)) := by
    have h := (((hM.const_mul 2).sub_const (1 / 6)).div_const 7).sub
      ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).mono_left hU)
    rw [sub_zero] at h
    exact h
  have hsize : ∀ᶠ n in U, f n ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hG, hU (eventually_gt_atTop 0)] with n h hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have bound := hs n h
    have hu : 12 * (M n : ℝ) ≤ 42 * (A n).card + n + 84 := by
      exact_mod_cast (show 12 * M n ≤ 42 * (A n).card + n + 84 by omega)
    unfold f
    rw [← mul_le_mul_iff_left₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne',
      div_mul_cancel₀ _ hn'.ne', div_mul_eq_mul_div, sub_mul, mul_assoc, div_mul_cancel₀ _ hn'.ne']
    linarith
  obtain ⟨S, B, P, a, hP, ha, hm, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood hM (by linarith) hf hsize
  have hd : ∀ᶠ n in U, 60 ∣ n := hG.mono fun _ h => h.1
  obtain ⟨hcap, μ, lam, hL, heq⟩ := hprofile hP ha hx hd hm
  exact heq.not_lt (seven_transfer hP hcap (by linarith) hM hf hsize (hG.mono hA) hB hloss
    (hG.mono hbad) μ lam hL)

/-- For a moving cutoff tending to three tenths, all competitive sets
eventually have few enough missing multiples for the finite counts. -/
theorem ramp_seven_stability {M : ℕ → ℕ}
    (hlim : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (3 / 10))) :
    ∀ᶠ n in atTop, 60 ∣ n → ¬ 7 ∣ n → ∀ A ⊆ Finset.Icc 1 (M n), Avoids A n →
      M n / 7 + ((M n + n) / 7 - n / 6) ≤ A.card →
      1000000 * ((multiplesInInterval (M n) 7 \ A).card + 100) ≤ n := by
  apply seven_stability_of_profile (by norm_num) (by norm_num) hlim
  intro U S P a hP ha hx hd hm
  have hm' : 13 / 210 ≤ P (3 / 10) := by linarith
  have hscale := seven_large hP hx hd hm'
  exact ⟨(Row16.scaled_all (s := 3 / 10) (by norm_num) (by norm_num)).profile_le
    hP (hd.and hx) ha (by linarith), seven_profile hP ha hx hd hm'⟩

end Erdos361.Reciprocal
