module

public import Erdos361.Exact.NinthsControl
import Erdos361.Exact.FifthsStability
import Erdos361.Exact.FinalTransfer
import Erdos361.UpperBound.Rows.Row18.Main
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Transferring the four-ninths classification

At the shorter rounding of four ninths, the interval count already
forces equality in the limiting quarter bound. Each of the four
profile alternatives gives the required bound on missing sites.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

theorem ninths_endpoint_stable (hc : NinthsProfile) :
    ∀ᶠ n : ℕ in atTop, 210 ∣ n →
      let T := n - 5 * n / 9 - 1
      ∀ A ⊆ Icc 1 T, Avoids A n → T - n / 3 ≤ A.card → NinthsDense n T A := by
  classical
  let T (n : ℕ) := n - 5 * n / 9 - 1
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | 210 ∣ n ∧ ∃ A ⊆ Icc 1 (T n), Avoids A n ∧
    T n - n / 3 ≤ A.card ∧ ¬ NinthsDense n (T n) A}
  have hfreq : ∃ᶠ n in atTop, n ∈ G := by
    apply hfail.mono
    intro n h
    dsimp only at h
    push Not at h
    exact h
  have : (atTop ⊓ 𝓟 G).NeBot := frequently_iff_neBot.mp hfreq
  let U := Ultrafilter.of (atTop ⊓ 𝓟 G)
  have hU : (U : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hG : ∀ᶠ n in (U : Filter ℕ), n ∈ G :=
    (Ultrafilter.of_le _).trans inf_le_right (mem_principal_self G)
  choose! A hA hav hs hbad using fun n (h : n ∈ G) => h.2
  have hgood : ∀ᶠ n in U, T n ≤ n ∧ A n ⊆ Icc 1 (T n) ∧ Avoids (A n) n := by
    filter_upwards [hG] with n hg
    exact ⟨by unfold T; omega, hA n hg, hav n hg⟩
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 (4 / 9)) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 2) hU
    refine Eventually.of_forall fun n => ?_
    have h := Shared.abs_reflectedCutoff_sub_le (by norm_num : (0 : ℝ) ≤ 5 / 9) (by norm_num) n
    have hfloor : ⌊(5 : ℝ) / 9 * n⌋₊ = 5 * n / 9 := by
      rw [div_mul_eq_mul_div]
      simpa using Nat.floor_div_eq_div (K := ℝ) (5 * n) 9
    rwa [hfloor, show (1 : ℝ) - 5 / 9 = 4 / 9 by norm_num] at h
  have hratio (i : ℕ) (hi : 0 < i) :
      Tendsto (fun n : ℕ => ((n / i : ℕ) : ℝ) / n) U (𝓝 (1 / (i : ℝ))) := by
    simpa using (final_ratio_limit (i := 1) hi).mono_left hU
  have hf := hT.sub (hratio 3 (by decide))
  rw [show (4 : ℝ) / 9 - 1 / (3 : ℕ) = 1 / 9 by norm_num] at hf
  have hsize : ∀ᶠ n in U,
      (T n : ℝ) / n - ((n / 3 : ℕ) : ℝ) / n ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hG] with n hg
    rw [sub_le_iff_le_add, ← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Nat.sub_le_iff_le_add.mp (hs n hg)
  obtain ⟨S, B, P, a, hP, ha, hlo, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood hT (by norm_num) hf hsize
  have hd := (hG.mono fun _ h => h.1).and hx
  have hm : P (4 / 9) = 1 / 9 := by
    have hle : a ≤ 4 / 9 := by
      by_contra! h
      linarith [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ h.le]
    linarith [(Row18.scaled_all (s := 4 / 9) (by norm_num) le_rfl).profile_le hP hd ha hle]
  have hbudget {g : ℕ → ℕ} (h : Tendsto (fun n => (g n : ℝ) / n) U (𝓝 0)) :
      ∀ᶠ n in U, 10 ^ 16 * g n ≤ n := by
    simpa only [Nat.add_zero, Nat.div_one] using eventual_linear_bound one_pos hU h (10 ^ 16) 0
  have htop : ∀ᶠ n in U, n / 3 ≤ T n := by
    filter_upwards [hU (eventually_ge_atTop 9)] with n hn
    unfold T
    omega
  have hstable : ∀ᶠ n in U, NinthsDense n (T n) (A n) := by
    rcases hc hP hd ha hm with h | h | ⟨hh, h4⟩ | ⟨h11, μ, lam, hL, he⟩
    · have ht := final_interval_transfer hP hm hT hf hsize (hG.mono hA) hB hloss
        (hratio 3 (by decide)) hT (htop.mono fun _ hn => ⟨hn, le_rfl⟩)
        (by norm_num; linarith)
      exact (hbudget ht).mono fun _ hn => Or.inl hn
    · have ht := final_interval_transfer hP hm hT hf hsize (hG.mono hA) hB hloss
        (hratio 10 (by decide)) (hratio 9 (by decide)) (htop.mono fun _ hn => by omega)
        (by norm_num; linarith)
      exact (hbudget ht).mono fun _ hn => Or.inr (Or.inl hn)
    · have h6 : ∀ᶠ n in U, 6 ∣ n ∧ ¬ 4 ∣ n :=
        (hG.mono fun _ h => dvd_trans (by decide : 6 ∣ 210) h.1).and h4
      obtain ⟨μ, lam, hL, he⟩ := four_full_label hP h6 hh
        (by norm_num : (0 : ℝ) ≤ 4 / 9) (by norm_num) (by linarith)
      have ht := final_label_transfer hP hm (by norm_num) hT hf hsize (hG.mono hA)
        hB hloss hL he
      filter_upwards [h4, eventual_linear_bound one_pos hU ht 100000 100000] with n hn hb
      exact Or.inr (Or.inr (Or.inl ⟨hn, by simpa [FourDense, Nat.mul_add] using hb⟩))
    · have ht := final_label_transfer hP hm (by norm_num) hT hf hsize (hG.mono hA)
        hB hloss hL he
      exact (h11.and (hbudget ht)).mono fun _ hn => Or.inr (Or.inr (Or.inr hn))
  obtain ⟨n, hg, h⟩ := (hG.and hstable).exists
  exact hbad n hg h

end Erdos361.Reciprocal
