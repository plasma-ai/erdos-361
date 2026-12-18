module

public import Erdos361.Exact.ElevenSideTransfer
import Erdos361.UpperBound.Rows.Row20.Main
import Erdos361.UpperBound.Rows.Row21.Main
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Transferring the order-eleven profile to both rounded prefixes -/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

/-- The bounded rounding allowance covers both columns. At the transition
the interval supplies a second benchmark for moving endpoints. -/
def ElevenSideNeed (s : ℝ) (j k N n : ℕ) (A : Finset ℕ) : Prop :=
  j * N ≤ 11 * (A.card + 100) + k * (n / 10) ∨
    s = 43 / 140 ∧ N - n / 4 ≤ A.card

def ElevenSideDense (s : ℝ) (N n : ℕ) (A : Finset ℕ) : Prop :=
  (s = 43 / 140 ∧ 100000 * (Ioc (n / 4) N \ A).card ≤ n) ∨
    let H := 10 ^ 12 * ((multiplesInInterval N 11 \ A).card + 1)
    if s < 3 / 10 then H + N ≤ 3 * (n / 10) else H + 3 * (n / 10) ≤ N

private theorem eleven_side_margin {U : Ultrafilter ℕ} {s : ℝ} {M H : ℕ → ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (hs : s ≠ 3 / 10)
    (hM : Tendsto (fun n => (M n : ℝ) / n) U (𝓝 s))
    (hH : Tendsto (fun n => (H n : ℝ) / n) U (𝓝 0)) :
    ∀ᶠ n in U, let D := 10 ^ 12 * (H n + 1)
      if s < 3 / 10 then D + M n ≤ 3 * (n / 10) else D + 3 * (n / 10) ≤ M n := by
  have ht : Tendsto (fun n : ℕ => ((3 * (n / 10) : ℕ) : ℝ) / n) U (𝓝 (3 / 10)) := by
    have h := (final_ratio_limit (i := 1) (j := 10) (by decide)).mono_left hU
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, one_mul,
      ← mul_div_assoc, mul_one] using h.const_mul 3
  let D (n : ℕ) := 10 ^ 12 * (H n + 1)
  have hD : Tendsto (fun n : ℕ => (D n : ℝ) / n) U (𝓝 0) := by
    have hone := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hU
    simpa only [D, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      mul_div_assoc, add_div, zero_add, mul_zero] using (hH.add hone).const_mul (10 ^ 12)
  have hpos := hU (eventually_gt_atTop 0)
  rcases lt_or_gt_of_ne hs with h | h
  · filter_upwards [hpos, (hD.add hM).eventually_lt ht (by linarith)] with n hn he
    rw [← add_div, div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)] at he
    simp only [ite_eq_left h]
    exact_mod_cast he.le
  · filter_upwards [hpos, (hD.add ht).eventually_lt hM (by linarith)] with n hn he
    rw [← add_div, div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)] at he
    simp only [ite_eq_right h.not_gt]
    exact_mod_cast he.le

/-- A full residue class leaves enough room before the nearest threshold,
even when the distance of the limiting cutoff to three tenths is small. -/
theorem eleven_side_stable {s : ℝ} {j k : ℕ} (hl : 83 / 280 < s) (hu : s ≤ 43 / 140)
    (hc : (s < 3 / 10 ∧ j = 3 ∧ k = 3 ∧ ElevenSideLeft s) ∨
      (3 / 10 < s ∧ j = 4 ∧ k = 6 ∧ ElevenSideRight s)) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 420 ∣ n → ∀ A ⊆ Icc 1 (M n), Avoids A n →
      ElevenSideNeed s j k (M n) n A → ElevenSideDense s (M n) n A := by
  classical
  let m := ((j : ℝ) * s - k * (1 / 10)) / 11
  have hm₀ : 0 < m := by
    rcases hc with ⟨_, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩ <;> dsimp [m] <;> linarith
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | 420 ∣ n ∧ ∃ A ⊆ Icc 1 (M n), Avoids A n ∧
    ElevenSideNeed s j k (M n) n A ∧ ¬ ElevenSideDense s (M n) n A}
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
  have h4 : Tendsto (fun n : ℕ => ((n / 4 : ℕ) : ℝ) / n) U (𝓝 (1 / 4)) := by
    simpa using (final_ratio_limit (i := 1) (j := 4) (by decide)).mono_left hU
  have h10 : Tendsto (fun n : ℕ => ((n / 10 : ℕ) : ℝ) / n) U (𝓝 (1 / 10)) := by
    simpa using (final_ratio_limit (i := 1) (j := 10) (by decide)).mono_left hU
  let f (n : ℕ) := min ((j * ((M n : ℝ) / n) - k * (((n / 10 : ℕ) : ℝ) / n) - 1100 / n) / 11)
    ((M n : ℝ) / n - ((n / 4 : ℕ) : ℝ) / n - (s - 1 / 4) + m)
  have hf : Tendsto f U (𝓝 m) := by
    have h₁ := (((hlim.const_mul (j : ℝ)).sub (h10.const_mul (k : ℝ))).sub
      ((tendsto_const_div_atTop_nhds_zero_nat (1100 : ℝ)).mono_left hU)).div_const 11
    have h₂ := ((hlim.sub h4).sub_const (s - 1 / 4)).add_const m
    simpa only [m, sub_zero, sub_self, zero_add, min_self] using h₁.min h₂
  have hsize : ∀ᶠ n in U, f n ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hG, hpos] with n hg hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rcases hs n hg with h | ⟨he, h⟩
    · apply min_le_of_left_le
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 11), mul_comm _ 11, ← mul_le_mul_iff_left₀ hn']
      simp only [mul_assoc, sub_mul, div_mul_cancel₀ _ hn'.ne']
      have h' : j * (M n : ℝ) ≤ 11 * ((A n).card + 100 : ℝ) + k * ((n / 10 : ℕ) : ℝ) := by
        exact_mod_cast h
      linarith
    · apply min_le_of_right_le
      have heq : m = s - 1 / 4 := by
        rcases hc with ⟨h, _, _, _⟩ | ⟨_, rfl, rfl, _⟩
        · linarith
        · dsimp [m]; linarith
      rw [heq, sub_add_cancel, sub_le_iff_le_add, ← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le_iff_le_add.mp h) hn'.le
  obtain ⟨S, B, P, a, hP, ha, hlo, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood hlim hm₀ hf hsize
  have hd := (hG.mono fun _ h => h.1).and hx
  have hclass : P s = m ∧ (s = 43 / 140 ∧ P (1 / 4) = 0 ∨
      ∃ μ lam : ZMod 11 → ℝ, LabelProfile U S s 11 μ lam ∧ μ 0 = s) := by
    have ht := (hd.mono fun _ hn => hn.1).and hP.omits
    rcases hc with ⟨h, rfl, rfl, hc⟩ | ⟨h, rfl, rfl, hc⟩
    · have hb := Shared.profileLeOfThreshold U S P 420 s _ hP.toIsProfile (by linarith) ht
        (Row20.holds s (by norm_num; exact hl.le) (by norm_num; exact h.le))
      norm_num [m] at hb hlo
      exact ⟨by dsimp [m]; linarith, Or.inr (hc hP hd ha (by linarith))⟩
    · have hb := Shared.profileLeOfThreshold U S P 420 s _ hP.toIsProfile (by linarith) ht
        (Row21.holds s (by norm_num; exact h.le) (by norm_num; exact hu))
      norm_num [m] at hb hlo
      exact ⟨by dsimp [m]; linarith, hc hP hd ha (by linarith)⟩
  obtain ⟨hm, h⟩ := hclass
  rcases h with ⟨he, hz⟩ | ⟨μ, lam, hL, he⟩
  · have hcut : ∀ᶠ n in U, n / 4 ≤ M n ∧ M n ≤ M n := by
      filter_upwards [hpos, hlim.eventually (lt_mem_nhds (by linarith : 1 / 4 < s))] with n hn h
      rw [lt_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)] at h
      have : n ≤ 4 * M n := by exact_mod_cast (show (n : ℝ) ≤ 4 * M n by linarith)
      omega
    have hfull : P s - P (1 / 4) = s - 1 / 4 := by
      rcases hc with ⟨h, _, _, _⟩ | ⟨_, rfl, rfl, _⟩
      · linarith
      · dsimp [m] at hm; linarith
    have ht := final_interval_transfer hP hm hlim hf hsize (hG.mono hA) hB hloss h4 hlim hcut hfull
    obtain ⟨n, hg, h⟩ := (hG.and (eventual_linear_bound one_pos hU ht 100000 0)).exists
    exact hbad n hg (Or.inl ⟨he, by simpa using h⟩)
  · have ht := final_label_transfer hP hm (by linarith) hlim hf hsize (hG.mono hA) hB hloss hL he
    have hne : s ≠ 3 / 10 := by rcases hc with h | h <;> linarith [h.1]
    obtain ⟨n, hg, h⟩ := (hG.and (eleven_side_margin hU hne hlim ht)).exists
    exact hbad n hg (Or.inr h)

end Erdos361.Reciprocal
