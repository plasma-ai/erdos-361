module

public import Erdos361.Exact.SevenJoinCount
import Erdos361.Exact.SevenJoinLarge
import Erdos361.Exact.SevenJoinSmall
import Erdos361.Exact.SevenProfileTransfer
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Stability at the order-seven transition

The large-minimum case has negligible mass through a fifth of the
target. In the small-minimum case the zero residue class is full.
For either alternative the discarded part of the core has zero density.
-/

@[expose] public section

open Filter Topology Finset
open scoped Classical

namespace Erdos361.Reciprocal

private theorem join_holes {A B : Finset ℕ} {M u : ℕ} {S : AddSubmonoid ℕ}
    (hA : A ⊆ Icc 1 M) (hsize : M - u ≤ A.card)
    (hb : B ⊆ A ∧ ∀ x ∈ B, x ∈ S) :
    (Ioc u M \ A).card + B.card ≤ semigroupPrefixCard S u + A.card := by
  have hsub : B ⊆ (Icc 1 u).filter (· ∈ S) ∪ (Ioc u M ∩ A) := by
    intro x hx
    have h := mem_Icc.mp (hA (hb.1 hx))
    rcases le_or_gt x u with hxu | hxu
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨h.1, hxu⟩, hb.2 x hx⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨mem_Ioc.mpr ⟨hxu, h.2⟩, hb.1 hx⟩)
  have h : B.card ≤ semigroupPrefixCard S u + (Ioc u M ∩ A).card :=
    (card_le_card hsub).trans (card_union_le _ _)
  have ht := card_sdiff_add_card_inter (Ioc u M) A
  rw [Nat.card_Ioc] at ht
  omega

private theorem join_fifth :
    Tendsto (fun n : ℕ => ((n / 5 : ℕ) : ℝ) / n) atTop (𝓝 (1 / 5)) := by
  apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
  refine Eventually.of_forall fun n => ?_
  have h := Shared.abs_floor_sub_le (by norm_num : (0 : ℝ) ≤ 1 / 5) n
  have he : ⌊1 / (5 : ℝ) * n⌋₊ = n / 5 := by
    rw [one_div, mul_comm, ← div_eq_mul_inv]
    exact_mod_cast Nat.floor_div_eq_div (K := ℝ) n 5
  rwa [he] at h

theorem seven_join_stability {M : ℕ → ℕ}
    (hlim : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (37 / 150))) :
    ∀ᶠ n in atTop, 60 ∣ n → ∀ A ⊆ Icc 1 (M n), Avoids A n →
      M n - n / 5 ≤ A.card → SevenJoinDense (M n) n A := by
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | 60 ∣ n ∧ ∃ A ⊆ Icc 1 (M n), Avoids A n ∧
    M n - n / 5 ≤ A.card ∧ ¬ SevenJoinDense (M n) n A}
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
  have hM := hlim.mono_left hU
  have hgood : ∀ᶠ n in U, M n ≤ n ∧ A n ⊆ Icc 1 (M n) ∧ Avoids (A n) n := by
    filter_upwards [hG, hM.eventually (gt_mem_nhds (by norm_num : (37 / 150 : ℝ) < 1)),
      hU (eventually_gt_atTop 0)] with n h ht hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hm : M n < n := by exact_mod_cast (div_lt_one hn').mp ht
    exact ⟨hm.le, hA n h, hav n h⟩
  have h5 := join_fifth.mono_left hU
  have hf := hM.sub h5
  rw [show (37 / 150 : ℝ) - 1 / 5 = 7 / 150 by norm_num] at hf
  have hsize : ∀ᶠ n in U, (M n : ℝ) / n - ((n / 5 : ℕ) : ℝ) / n ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hG] with n h
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [sub_le_iff_le_add]
    exact_mod_cast (show M n ≤ (A n).card + n / 5 by have := hs n h; omega)
  obtain ⟨S, B, P, a, hP, _, hm, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood hM (by norm_num) hf hsize
  have hd := (hG.mono fun _ h => h.1).and hx
  rcases le_total a (2 / 25) with ha | ha
  · obtain ⟨he, hfill⟩ := seven_join_small hP hd hm ha
    obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := 37 / 150) (by norm_num) 7
    apply (hfill μ lam hL).not_lt
    exact seven_transfer hP he.le (by norm_num) hM hf hsize (hG.mono hA) hB hloss
      (hG.mono fun n h => lt_of_not_ge fun hh => hbad n h (Or.inr hh)) μ lam hL
  obtain ⟨_, hp⟩ := seven_join_large hP hd hm ha
  have hm₀ := Shared.profileAlongCutoffs U S P hP.toIsProfile _ _ h5
  rw [hp] at hm₀
  have hone := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).mono_left hU
  have hlim₀ := ((hm₀.add hloss).add hone).const_mul 200000
  have hfalse : (1 : ℝ) ≤ 200000 * (0 + 0 + 0) := by
    refine ge_of_tendsto hlim₀ ?_
    filter_upwards [hG, hB, hU (eventually_gt_atTop 0),
      hM.eventually (lt_mem_nhds (by norm_num : (245 : ℝ) / 1000 < 37 / 150))]
      with n h hb hn hcut
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [lt_div_iff₀ hn'] at hcut
    have hN : 245 * n ≤ 1000 * M n := by
      exact_mod_cast (show 245 * (n : ℝ) ≤ 1000 * M n by linarith)
    have hholes := join_holes (u := n / 5) (hA n h) (hs n h) hb
    have hh := lt_of_not_ge (fun hh => hbad n h (Or.inl hh))
    have hnat : n + 200000 * (B n).card ≤
        200000 * (semigroupPrefixCard (S n) (n / 5) + (A n).card + 1) := by omega
    have hc := Nat.cast_le (α := ℝ) |>.mpr hnat
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hc
    simp only [← add_div, ← mul_div_assoc, le_div_iff₀ hn', one_mul]
    linarith only [hc]
  norm_num at hfalse

end Erdos361.Reciprocal
