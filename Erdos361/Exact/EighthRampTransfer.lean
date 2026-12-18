module

public import Erdos361.Exact.EighthRampData
public import Erdos361.Exact.FinalLabelTransfer
public import Erdos361.Exact.FinalTransfer
import Erdos361.UpperBound.Rows.Row22.Main
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Transferring equality on the order-eleven ramp above three eighths

A competitive prefix has sublinear loss in the multiples of eleven
or in every full interval supplied by an alternative profile at a tie.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

/-- Every full interval of the profile transfers to the original set. -/
def EighthRampFull (U : Ultrafilter ℕ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) (P : ℝ → ℝ) : Prop :=
  ∀ {u v : ℕ → ℕ} {l r : ℝ}, Tendsto (fun n => (u n : ℝ) / n) U (𝓝 l) →
    Tendsto (fun n => (v n : ℝ) / n) U (𝓝 r) → (∀ᶠ n in U, u n ≤ v n ∧ v n ≤ M n) →
    P r - P l = r - l → Tendsto (fun n => ((Ioc (u n) (v n) \ A n).card : ℝ) / n) U (𝓝 0)

/-- The rounding allowance covers the shorter cutoff and the part
of a reflected competitor left after pairing above that cutoff. -/
theorem eighth_ramp_stable {s : ℝ} (hl : 91 / 240 ≤ s) (hu : s ≤ 27 / 70)
    {M : ℕ → ℕ} (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s))
    (F : ℕ → Finset ℕ → Prop)
    (hc : ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
      {A : ℕ → Finset ℕ}, EighthRampData U S P a s → EighthRampFull U M A P →
        ∀ᶠ n in U, F n (A n)) :
    ∀ᶠ n in atTop, 420 ∣ n → ¬ 11 ∣ n → ∀ A ⊆ Icc 1 (M n), Avoids A n →
      4 * M n ≤ 11 * (A.card + 100) + 6 * (n / 10) →
        10 ^ 12 * ((multiplesInInterval (M n) 11 \ A).card + 1) ≤ n / 10 ∨ F n A := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | (420 ∣ n ∧ ¬ 11 ∣ n) ∧ ∃ A ⊆ Icc 1 (M n), Avoids A n ∧
    4 * M n ≤ 11 * (A.card + 100) + 6 * (n / 10) ∧
    n / 10 < 10 ^ 12 * ((multiplesInInterval (M n) 11 \ A).card + 1) ∧ ¬ F n A}
  have hfreq : ∃ᶠ n in atTop, n ∈ G := by
    apply hfail.mono
    intro n h
    push Not at h
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  have : (atTop ⊓ 𝓟 G).NeBot := frequently_iff_neBot.mp hfreq
  let U := Ultrafilter.of (atTop ⊓ 𝓟 G)
  have hU : (U : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hG : ∀ᶠ n in (U : Filter ℕ), n ∈ G :=
    (Ultrafilter.of_le _).trans inf_le_right (mem_principal_self G)
  choose! A hA hav hs hholes hbad using fun n (h : n ∈ G) => h.2
  have hpos := hU (eventually_gt_atTop 0)
  have hlim := hM.mono_left hU
  have hgood : ∀ᶠ n in U, M n ≤ n ∧ A n ⊆ Icc 1 (M n) ∧ Avoids (A n) n := by
    filter_upwards [hG, hpos, hlim.eventually (gt_mem_nhds (show s < 1 by linarith))]
      with n hg hn h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by exact_mod_cast ((div_lt_one hn').mp h).le, hA n hg, hav n hg⟩
  let m := (4 * s - 3 / 5) / 11
  let f (n : ℕ) := (4 * ((M n : ℝ) / n) - 3 / 5 - 1100 / n) / 11
  have hf : Tendsto f U (𝓝 m) := by
    have h := ((hlim.const_mul 4).sub_const (3 / 5)).sub
      ((tendsto_const_div_atTop_nhds_zero_nat (1100 : ℝ)).mono_left hU)
    simpa only [sub_zero] using h.div_const 11
  have hsize : ∀ᶠ n in U, f n ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hG, hpos] with n hg hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h : 40 * M n ≤ 110 * ((A n).card + 100) + 6 * n := by
      have := hs n hg
      omega
    have h' : 40 * (M n : ℝ) ≤ 110 * ((A n).card + 100 : ℝ) + 6 * n := by exact_mod_cast h
    unfold f
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 11), mul_comm _ 11, ← mul_le_mul_iff_left₀ hn']
    simp only [mul_assoc, sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith
  obtain ⟨S, B, P, a, hP, ha, hlo, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood hlim (show 0 < m by unfold m; linarith) hf hsize
  have hS := hG.mono fun _ h => h.1
  have hb := Shared.profileLeOfThreshold U S P 420 s _ hP.toIsProfile (by linarith)
    ((hS.mono fun _ h => h.1).and hP.omits)
    (Row22.holds s (by norm_num; exact hl) (by norm_num; exact hu))
  have hm : P s = m := by
    norm_num at hb
    exact le_antisymm (by unfold m; linarith) hlo
  have h11 (μ lam : ZMod 11 → ℝ) (hL : LabelProfile U S s 11 μ lam) : μ 0 < s := by
    have hw := labelMass_le_width (by decide) hP (by linarith) hL 0
    apply lt_of_le_of_ne (hw.trans (max_le (by linarith) (sub_le_self s ha)))
    intro he
    have ht := final_label_transfer hP hm (by linarith) hlim hf hsize (hG.mono hA) hB hloss hL he
    obtain ⟨n, hg, h⟩ :=
      (hG.and (eventual_linear_bound (by decide : 0 < 10) hU ht (10 ^ 12) (10 ^ 12))).exists
    exact (hholes n hg).not_ge (by rwa [Nat.mul_add, Nat.mul_one])
  have hfull : EighthRampFull U M A P := fun hu hv hcut he =>
    final_interval_transfer hP hm hlim hf hsize (hG.mono hA) hB hloss hu hv hcut he
  obtain ⟨n, hg, h⟩ := (hG.and (hc ⟨hP, hS, hx, hl, hu, ha, hm, h11⟩ hfull)).exists
  exact hbad n hg h

/-- Both cutoffs stay a fixed distance from all active thresholds. -/
theorem eighth_ramp_room {s : ℝ} (hl : 91 / 240 ≤ s) (hu : s ≤ 27 / 70)
    {M : ℕ → ℕ} (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 375 * n ≤ 1000 * M n ∧ 1000 * M n ≤ 390 * n := by
  filter_upwards [eventually_gt_atTop 0,
    hM.eventually (lt_mem_nhds (by linarith : 375 / 1000 < s)),
    hM.eventually (gt_mem_nhds (by linarith : s < 390 / 1000))] with n hn hlo hhi
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [lt_div_iff₀ hn'] at hlo
  rw [div_lt_iff₀ hn'] at hhi
  exact ⟨by exact_mod_cast (show 375 * (n : ℝ) ≤ 1000 * M n by linarith),
    by exact_mod_cast (show 1000 * (M n : ℝ) ≤ 390 * n by linarith)⟩

end Erdos361.Reciprocal
