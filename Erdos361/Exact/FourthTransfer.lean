module

public import Erdos361.Exact.FourthTransferDefs
public import Erdos361.Exact.FourthProfileDefs
import Erdos361.Exact.FourthTransferMass
import Erdos361.Exact.FourthTransferNine
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # From the six fourth-band profiles to finite density bounds -/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

private theorem fourth_eventual_case {U : Ultrafilter ℕ} {p : ℕ} {l b : ℝ}
    (hd : ∀ᶠ n in U, FourthClass p l b n) : FourthCase U p l b := by
  obtain ⟨n, _, hn⟩ := hd.exists
  rcases hn with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩
  · refine Or.inl ⟨rfl, rfl, rfl, hd.mono fun _ h => ?_⟩
    exact (h.2.resolve_right (by rintro (⟨e, _⟩ | ⟨e, _⟩) <;> omega)).2.2.2
  · refine Or.inr (Or.inl ⟨rfl, rfl, rfl, hd.mono fun _ h => ?_⟩)
    exact ((h.2.resolve_left (by rintro ⟨e, _⟩; omega)).resolve_right
      (by rintro ⟨e, _⟩; omega)).2.2.2
  · refine Or.inr (Or.inr ⟨rfl, rfl, rfl, hd.mono fun _ h => ?_⟩)
    exact ((h.2.resolve_left (by rintro ⟨e, _⟩; omega)).resolve_left
      (by rintro ⟨e, _⟩; omega)).2.2.2

private theorem fourth_transfer_shapes {U : Ultrafilter ℕ} {M : ℕ → ℕ} {A B : ℕ → Finset ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s m l b : ℝ} {f : ℕ → ℝ} {p : ℕ}
    (hP : StandingProfile U S P a) (hm : P s = m) (hs : 1 / 5 < s)
    (hM : Tendsto (fun n => (M n : ℝ) / n) U (𝓝 s))
    (hf : Tendsto f U (𝓝 m)) (hsize : ∀ᶠ n in U, f n ≤ ((A n).card : ℝ) / n)
    (hA : ∀ᶠ n in U, A n ⊆ Icc 1 (M n))
    (hB : ∀ᶠ n in U, B n ⊆ A n ∧ ∀ x ∈ B n, x ∈ S n)
    (hloss : Tendsto (fun n => (((A n).card : ℝ) - (B n).card) / n) U (𝓝 0))
    (hc : FourthCase U p l b) (h : FourthProfileShape U S P s p l b) :
    ∀ᶠ n in U, FourthDense p s l b (M n) n (A n) := by
  have hU := hP.le_atTop
  have hpos := hU (eventually_gt_atTop 0)
  have hcut (j : ℕ) (hj : 5 ≤ j) : ∀ᶠ n in U, n / j ≤ M n := by
    have h₁ : Tendsto (fun n : ℕ => ((n / j : ℕ) : ℝ) / n) U (𝓝 (1 / j)) := by
      simpa using (final_ratio_limit (i := 1) (j := j) (by omega)).mono_left hU
    have ht := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5)
      (show (5 : ℝ) ≤ j by exact_mod_cast hj)
    filter_upwards [hpos, h₁.eventually_lt hM (ht.trans_lt hs)] with n hn h
    rw [div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)] at h
    exact Nat.cast_le.mp h.le
  have hband (j : ℕ) (hj : 5 ≤ j)
      (hfull : P (1 / j) - P (1 / (j + 1)) = 1 / j - 1 / (j + 1)) :
      ∀ᶠ n in U, 10 ^ 18 * (Ioc (n / (j + 1)) (n / j) \ A n).card ≤ n := by
    have h₀ : Tendsto (fun n : ℕ => ((n / (j + 1) : ℕ) : ℝ) / n) U (𝓝 (1 / (j + 1))) := by
      simpa using (final_ratio_limit (i := 1) (j := j + 1) (by omega)).mono_left hU
    have h₁ : Tendsto (fun n : ℕ => ((n / j : ℕ) : ℝ) / n) U (𝓝 (1 / j)) := by
      simpa using (final_ratio_limit (i := 1) (j := j) (by omega)).mono_left hU
    have hv : ∀ᶠ n in U, n / (j + 1) ≤ n / j ∧ n / j ≤ M n :=
      (hcut j hj).mono fun _ h => ⟨Nat.div_le_div_left (by omega) (by omega), h⟩
    have ht := final_interval_transfer hP hm hM hf hsize hA hB hloss h₀ h₁ hv hfull
    simpa only [Nat.add_zero, Nat.div_one] using
      eventual_linear_bound one_pos hU ht (10 ^ 18) 0
  rcases h with ⟨hl, h⟩ | ⟨ht, hl, h⟩ | ⟨hb, h⟩ | ⟨hl, hb, hp, μ, lam, hL, h⟩ |
      ⟨hp, he, μ, lam, hL, hμ, ht⟩ | ⟨hp, he, μ, lam, hL, hz, r, hr, hn, hμ, ht⟩
  · exact (hband 5 (by decide) (by norm_num; linarith)).mono fun _ h => Or.inl ⟨hl, h⟩
  · exact (hband 9 (by decide) (by norm_num; linarith)).mono fun _ h =>
      Or.inr (Or.inl ⟨ht, hl, h⟩)
  · have h₀ : Tendsto (fun n : ℕ => ((n / 5 : ℕ) : ℝ) / n) U (𝓝 (1 / 5)) := by
      simpa using (final_ratio_limit (i := 1) (j := 5) (by decide)).mono_left hU
    have hv : ∀ᶠ n in U, n / 5 ≤ M n ∧ M n ≤ M n :=
      (hcut 5 (by decide)).mono fun _ h => ⟨h, le_rfl⟩
    have ht := final_interval_transfer hP hm hM hf hsize hA hB hloss h₀ hM hv h
    filter_upwards [eventual_linear_bound one_pos hU ht 100000000 100000000] with n hn
    exact Or.inr (Or.inr (Or.inl ⟨hb, by simpa [Nat.mul_add] using hn⟩))
  · have : NeZero p := ⟨by
      rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide⟩
    have ht := final_label_transfer hP hm (by linarith) hM hf hsize hA hB hloss hL h
    filter_upwards [eventual_linear_bound one_pos hU ht (10 ^ 18) 0] with n hn
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, hb, hp, by simpa using hn⟩)))
  · let X (n : ℕ) := (Ioc (n / 6) (M n)).filter fun x => x % 2 = 1
    have h₀ : Tendsto (fun n : ℕ => ((n / 6 : ℕ) : ℝ) / n) U (𝓝 (1 / 6)) := by
      simpa using (final_ratio_limit (i := 1) (j := 6) (by decide)).mono_left hU
    have hX : ∀ᶠ n in U, ∀ x ∈ X n, n / 6 ≤ x ∧ x ≤ M n ∧ (x : ZMod 2) = 1 := by
      refine Eventually.of_forall fun n x hx => ?_
      obtain ⟨hx, h₂⟩ := mem_filter.mp hx
      exact ⟨(mem_Ioc.mp hx).1.le, (mem_Ioc.mp hx).2, by
        simpa using (ZMod.natCast_eq_natCast_iff x 1 2).mpr h₂⟩
    have hodd := fifth_label_transfer hP hm (by linarith) hM hf hsize hA hB hloss h₀ hL
      (by linarith) hμ ht.ge hX
    filter_upwards [eventual_linear_bound one_pos hU hodd (10 ^ 18) 0] with n hn
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, he, by simpa using hn⟩))))
  · subst s
    exact (fourth_transfer_nine hP hm hM hf hsize hA hB hloss hL hz hr hn hμ ht).mono
      fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, rfl, h⟩))))

theorem fourth_stable {p : ℕ} {s l b : ℝ} (hl : 1 / 5 < s) (hu : s < 1 / 4)
    (hc : FourthProfile s) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, FourthClass p l b n → ∀ A ⊆ Icc 1 (M n), Avoids A n →
      FourthNeed p s l b (M n) n A → FourthDense p s l b (M n) n A := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | FourthClass p l b n ∧ ∃ A ⊆ Icc 1 (M n), Avoids A n ∧
    FourthNeed p s l b (M n) n A ∧ ¬ FourthDense p s l b (M n) n A}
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
  have hgood : ∀ᶠ n in U, M n ≤ n ∧ A n ⊆ Icc 1 (M n) ∧ Avoids (A n) n := by
    filter_upwards [hG, hU (eventually_gt_atTop 0),
      hlim.eventually (gt_mem_nhds (show s < 1 by linarith))] with n hg hn h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by exact_mod_cast ((div_lt_one hn').mp h).le, hA n hg, hav n hg⟩
  have hcase := fourth_eventual_case (hG.mono fun _ h => h.1)
  obtain ⟨hpos, f, hf, hsize⟩ := fourth_need_limit hU hlim hcase (hG.mono hs)
  obtain ⟨S, B, P, a, hP, ha, hlo, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood hlim hpos hf hsize
  obtain ⟨hm, hshape⟩ := hc hP ((hG.mono fun _ h => h.1.1).and hx) ha hcase hlo
  have ht := fourth_transfer_shapes hP hm hl hlim hf hsize (hG.mono hA) hB hloss hcase hshape
  obtain ⟨n, hg, hn⟩ := (hG.and ht).exists
  exact hbad n hg hn

end Erdos361.Reciprocal
