module

public import Erdos361.Exact.FourTransfer
public import Erdos361.Exact.FourExact
import Erdos361.Exact.FourZero
import Erdos361.Exact.FinalTransfer
import Erdos361.UpperBound.Rows.Row18.Main
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Passing from the equality cases to the finite alternatives

A positive minimum forces the exceptional cutoff and a full first
band. A minimum of scale zero forces the multiples of four.
-/

@[expose] public section

open Filter Topology Finset
open scoped Classical

namespace Erdos361.Reciprocal

def QuarterBridgeControl (s : ℝ) : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 210 ∣ n ∧ 0 < leastPositive (S n)) →
      (∀ᶠ n in U, ¬ 4 ∣ n) → 0 < a → P s = s / 4 →
        s = 3 / 7 ∧ P (1 / 7) - P (1 / 8) = 1 / 7 - 1 / 8

theorem quarter_bridge_regular {s : ℝ} (hl : 5 / 12 ≤ s) (hu : s < 4 / 9)
    (hc : QuarterBridgeControl s) (hne : s ≠ 3 / 7) : FourControl 210 s := by
  intro U S P a hP hS h4 ha hm
  rcases ha.eq_or_lt with he | hp
  · exact four_zero_right hP hS (by linarith) hu he.symm hm
  have hle := Row18.profile_le_right hP (hS.mono fun _ h => h.1) hl hu.le hp
  exact (hne (hc hP hS h4 hp (le_antisymm hle hm)).1).elim

theorem quarter_bridge_stability (hc : QuarterBridgeControl (3 / 7)) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, 210 ∣ n → ¬ 4 ∣ n → ∀ A ⊆ Icc 1 (3 * n / 7), Avoids A n →
      3 * n / 7 / 4 ≤ A.card → FourDense (3 * n / 7) n A ∨
        K * (Ioc (n / 8) (n / 7) \ A).card ≤ n := by
  let M := fun n : ℕ => 3 * n / 7
  have hlim : Tendsto (fun n : ℕ => ((M n : ℝ) / n)) atTop (𝓝 (3 / 7 : ℝ)) := by
    simpa [M] using final_ratio_limit (i := 3) (j := 7) (by decide)
  have hu : (3 : ℝ) / 7 < 9 / 20 := by norm_num
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | 210 ∣ n ∧ ¬ 4 ∣ n ∧ ∃ A ⊆ Icc 1 (M n), Avoids A n ∧
    M n / 4 ≤ A.card ∧ ¬ FourDense (M n) n A ∧ n < K * (Ioc (n / 8) (n / 7) \ A).card}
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
  have hM := hlim.mono_left hU
  have hroom : ∀ᶠ n in U, 20 * M n ≤ 9 * n := by
    filter_upwards [hU (eventually_gt_atTop 0), hM.eventually (gt_mem_nhds hu)] with n hn hm
    rw [div_lt_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)] at hm
    exact_mod_cast (show 20 * (M n : ℝ) ≤ 9 * n by linarith)
  have hgood : ∀ᶠ n in U, M n ≤ n ∧ A n ⊆ Icc 1 (M n) ∧ Avoids (A n) n := by
    filter_upwards [hG, hroom] with n h hm
    exact ⟨by omega, hA n h, hav n h⟩
  let f (n : ℕ) := ((M n : ℝ) / n) / 4 - 1 / n
  have hf : Tendsto f U (𝓝 ((3 : ℝ) / 7 / 4)) := by
    simpa only [sub_zero] using (hM.div_const 4).sub
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hU)
  have hsize : ∀ᶠ n in U, f n ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hG, hU (eventually_gt_atTop 0)] with n h hn
    have ht := hs n h
    have ht' : (M n : ℝ) ≤ 4 * (A n).card + 4 := by
      exact_mod_cast (show M n ≤ 4 * (A n).card + 4 by omega)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    unfold f
    rw [div_right_comm, ← sub_div, div_le_div_iff_of_pos_right hn']
    linarith
  obtain ⟨S, B, P, a, hP, ha, hm, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood hM (by linarith) hf hsize
  have hS := (hG.mono fun _ h => h.1).and hx
  rcases ha.eq_or_lt with he | hp
  · have hh := four_zero_right hP hS (by norm_num) (by norm_num) he.symm hm
    have hcore := four_core hP (hG.mono fun _ h => ⟨(by decide : 6 ∣ 210).trans h.1, h.2.1⟩) hh
    have hbig : ∀ᶠ n in U, 200000 ≤ n := hU (eventually_ge_atTop 200000)
    obtain ⟨n, hn, hg, hmn, hb, hdiv, hsmall⟩ := (hbig.and
      (hG.and (hroom.and (hB.and (hcore.and (hloss.eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 200000)))))))).exists
    have hsub : B n ⊆ multiplesInInterval (M n) 4 := by
      intro x hx
      obtain ⟨hx1, hxN⟩ := mem_Icc.mp (hA n hg (hb.1 hx))
      have := hdiv x (hb.2 _ hx) (by omega)
      exact mem_image.mpr ⟨x / 4, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    have hholes := card_le_card (sdiff_subset_sdiff (Subset.refl (multiplesInInterval (M n) 4)) hb.1)
    rw [card_sdiff_of_subset hsub, multiplesInInterval_card _ (by decide : 0 < 4)] at hholes
    rw [div_lt_iff₀ (by exact_mod_cast (show 0 < n by omega) : (0 : ℝ) < n)] at hsmall
    have hbound : 200000 * (A n).card ≤ n + 200000 * (B n).card := by
      exact_mod_cast (show 200000 * ((A n).card : ℝ) ≤ n + 200000 * (B n).card by linarith)
    apply (hbad n hg).1
    have := hs n hg
    unfold FourDense
    omega

  have heq := le_antisymm (Row18.profile_le_right hP (hG.mono fun _ h => h.1)
    (by norm_num) (by norm_num) hp) hm
  have hfull := (hc hP hS (hG.mono fun _ h => h.2.1) hp heq).2
  have h₈ : Tendsto (fun n : ℕ => ((n / 8 : ℕ) : ℝ) / n) U (𝓝 (1 / 8)) := by
    simpa using (final_ratio_limit (i := 1) (j := 8) (by decide)).mono_left hU
  have h₇ : Tendsto (fun n : ℕ => ((n / 7 : ℕ) : ℝ) / n) U (𝓝 (1 / 7)) := by
    simpa using (final_ratio_limit (i := 1) (j := 7) (by decide)).mono_left hU
  have ht := final_interval_transfer hP heq hM hf hsize (hG.mono hA) hB hloss h₈ h₇
    (Eventually.of_forall fun n => by unfold M; omega) hfull
  have hpos : ∀ᶠ n in U, 0 < n := hU (eventually_gt_atTop 0)
  obtain ⟨n, hg, hn, hs⟩ := (hG.and (hpos.and
    ((ht.const_mul (K : ℝ)).eventually (gt_mem_nhds (by simp : (K : ℝ) * 0 < 1))))).exists
  rw [← mul_div_assoc, div_lt_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n), one_mul] at hs
  exact (hbad n hg).2.not_ge (by exact_mod_cast hs.le)

end Erdos361.Reciprocal
