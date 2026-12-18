module

public import Erdos361.Exact.TenSideTransfer
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Stability for both columns between three tenths and eleven thirty-sixths -/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

/-- Normalize the construction that is active at the limiting cutoff.
At a tie the band count alone gives the required limit. -/
private theorem ten_side_need_limit {U : Ultrafilter ℕ} {M : ℕ → ℕ} {A : ℕ → Finset ℕ}
    {s l m : ℝ} {d : ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    (hM : Tendsto (fun n => (M n : ℝ) / n) U (𝓝 s))
    (hr : (d = 4620 ∧ l = 133 / 440 ∧ m = max (3 / 55) ((4 * s - 1 / 2) / 13)) ∨
      (d = 60060 ∧ l = 67 / 220 ∧ m = max (3 / 55) (s - 1 / 4)))
    (hneed : ∀ᶠ n in U, TenSideNeed s l d (M n) n (A n)) :
    ∃ f : ℕ → ℝ, Tendsto f U (𝓝 m) ∧ ∀ᶠ n in U, f n ≤ ((A n).card : ℝ) / n := by
  rcases le_or_gt s l with h | h
  · have hm : m = 3 / 55 := by
      rcases hr with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> exact max_eq_left (by linarith)
    rw [hm]
    refine ⟨fun n => ((3 * n / 55 : ℕ) : ℝ) / n, ?_, ?_⟩
    · simpa using (final_ratio_limit (i := 3) (j := 55) (by decide)).mono_left hU
    · filter_upwards [hneed] with n hn
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hn.1 h)) (Nat.cast_nonneg n)
  rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [max_eq_right (by linarith)]
    have hv : Tendsto (fun n : ℕ => ((n / 12 : ℕ) : ℝ) / n) U (𝓝 (1 / 12)) := by
      simpa using (final_ratio_limit (i := 1) (j := 12) (by decide)).mono_left hU
    have hf := (((hM.const_mul 4).sub (hv.const_mul 6)).sub
      ((tendsto_const_div_atTop_nhds_zero_nat (300 : ℝ)).mono_left hU)).div_const 13
    rw [sub_zero, show 6 * (1 / 12 : ℝ) = 1 / 2 by norm_num] at hf
    refine ⟨_, hf, ?_⟩
    filter_upwards [hneed, hU (eventually_gt_atTop 0)] with n hn hn₀
    have hs : 4 * M n ≤ 13 * (A n).card + 6 * (n / 12) + 300 := hn.2 h.le
    have hs' : 4 * (M n : ℝ) ≤ 13 * (A n).card + 6 * ((n / 12 : ℕ) : ℝ) + 300 := by
      exact_mod_cast hs
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 13), mul_comm _ 13, ← mul_le_mul_iff_left₀ hn']
    simp only [mul_assoc, sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith
  · rw [max_eq_right (by linarith)]
    have hq : Tendsto (fun n : ℕ => ((n / 4 : ℕ) : ℝ) / n) U (𝓝 (1 / 4)) := by
      simpa using (final_ratio_limit (i := 1) (j := 4) (by decide)).mono_left hU
    refine ⟨_, hM.sub hq, ?_⟩
    filter_upwards [hneed] with n hn
    have hs : M n - n / 4 ≤ (A n).card := hn.2 h.le
    rw [sub_le_iff_le_add, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le_iff_le_add.mp hs)
      (Nat.cast_nonneg n)

/-- A maximizing prefix has the first band, a full class of multiples
or the terminal interval. Both alternatives remain available at a tie. -/
theorem ten_side_stable {d : ℕ} {s l : ℝ} (hl : 3 / 10 < s) (hu : s < 11 / 36)
    (hc : (d = 4620 ∧ l = 133 / 440 ∧ TenSideFree s) ∨
      (d = 60060 ∧ l = 67 / 220 ∧ TenSideDiv s))
    {M : ℕ → ℕ} (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, d ∣ n → ∀ A ⊆ Icc 1 (M n), Avoids A n →
      TenSideNeed s l d (M n) n A → TenSideDense s l d (M n) n A := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | d ∣ n ∧ ∃ A ⊆ Icc 1 (M n), Avoids A n ∧
    TenSideNeed s l d (M n) n A ∧ ¬ TenSideDense s l d (M n) n A}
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
  have hpos : ∀ᶠ n : ℕ in U, 0 < n := hU (eventually_gt_atTop 0)
  have hlim := hM.mono_left hU
  have hgood : ∀ᶠ n in U, M n ≤ n ∧ A n ⊆ Icc 1 (M n) ∧ Avoids (A n) n := by
    filter_upwards [hG, hpos, hlim.eventually (gt_mem_nhds (show s < 1 by linarith))]
      with n hg hn h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by exact_mod_cast ((div_lt_one hn').mp h).le, hA n hg, hav n hg⟩
  let m := if d = 4620 then max (3 / 55) ((4 * s - 1 / 2) / 13) else max (3 / 55) (s - 1 / 4)
  have hm₀ : 0 < m := by unfold m; split <;> exact lt_max_of_lt_left (by norm_num)
  obtain ⟨f, hf, hsize⟩ := ten_side_need_limit (m := m) hU hlim (by
    rcases hc with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl, rfl⟩) (hG.mono hs)
  obtain ⟨S, B, P, a, hP, ha, hlo, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood hlim hm₀ hf hsize
  have hd := (hG.mono fun _ h => h.1).and hx
  have hclass : P s = m ∧ ((s ≤ l ∧ P (1 / 10) - P (1 / 11) = 1 / 110) ∨
      (l ≤ s ∧ if d = 4620 then ∃ μ lam : ZMod 13 → ℝ, LabelProfile U S s 13 μ lam ∧ μ 0 = s
        else P (1 / 4) = 0)) := by
    rcases hc with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ <;> exact h hP hd ha hlo
  obtain ⟨hm, h⟩ := hclass
  rcases h with ⟨hb, hband⟩ | ⟨hb, hother⟩
  · have h11 : Tendsto (fun n : ℕ => ((n / 11 : ℕ) : ℝ) / n) U (𝓝 (1 / 11)) := by
      simpa using (final_ratio_limit (i := 1) (j := 11) (by decide)).mono_left hU
    have h10 : Tendsto (fun n : ℕ => ((n / 10 : ℕ) : ℝ) / n) U (𝓝 (1 / 10)) := by
      simpa using (final_ratio_limit (i := 1) (j := 10) (by decide)).mono_left hU
    have hcut : ∀ᶠ n in U, n / 11 ≤ n / 10 ∧ n / 10 ≤ M n := by
      filter_upwards [hpos, h10.eventually_lt hlim (by linarith)] with n hn h
      rw [div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)] at h
      exact ⟨by omega, Nat.cast_le.mp h.le⟩
    have ht := final_interval_transfer hP hm hlim hf hsize (hG.mono hA) hB hloss h11 h10 hcut
      (by linarith)
    obtain ⟨n, hg, h⟩ := (hG.and (eventual_linear_bound one_pos hU ht (10 ^ 12) 0)).exists
    exact hbad n hg (Or.inl ⟨hb, by simpa using h⟩)
  rcases hc with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
  · rw [ite_eq_left rfl] at hother
    obtain ⟨μ, lam, hL, he⟩ := hother
    have ht := final_label_transfer hP hm (by linarith) hlim hf hsize (hG.mono hA) hB hloss hL he
    obtain ⟨n, hg, h⟩ := (hG.and
      (eventual_linear_bound (k := 12) (by decide) hU ht (10 ^ 12) (10 ^ 12))).exists
    exact hbad n hg (Or.inr ⟨hb, by simpa [Nat.mul_add] using h⟩)
  · rw [ite_eq_right (by decide : (60060 : ℕ) ≠ 4620)] at hother
    have hq : Tendsto (fun n : ℕ => ((n / 4 : ℕ) : ℝ) / n) U (𝓝 (1 / 4)) := by
      simpa using (final_ratio_limit (i := 1) (j := 4) (by decide)).mono_left hU
    have hcut : ∀ᶠ n in U, n / 4 ≤ M n ∧ M n ≤ M n := by
      filter_upwards [hpos, hq.eventually_lt hlim (by linarith)] with n hn h
      rw [div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)] at h
      exact ⟨Nat.cast_le.mp h.le, le_rfl⟩
    have hfull : P s - P (1 / 4) = s - 1 / 4 := by
      rw [hm, hother, sub_zero]
      exact max_eq_right (by linarith)
    have ht := final_interval_transfer hP hm hlim hf hsize (hG.mono hA) hB hloss hq hlim hcut hfull
    obtain ⟨n, hg, h⟩ := (hG.and (eventual_linear_bound one_pos hU ht 100000 0)).exists
    exact hbad n hg (Or.inr ⟨hb, by simpa using h⟩)

end Erdos361.Reciprocal
