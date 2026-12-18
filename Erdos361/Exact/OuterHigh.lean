module

public import Erdos361.Exact.ResidueUpper
public import Mathlib.Order.Filter.AtTopBot.Basic
import Erdos361.Exact.OuterCompletion
import Erdos361.Exact.OuterProgression
import Erdos361.Exact.OuterPairs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Upper bound at the complementary cutoff

A nonmultiple in the prefix would exclude many upper partners in
one residue class. Most of the lower partners must then be present,
and their subset sums force the target residue.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Any prefix nonmultiple forces more than q empty pairs when the
two kinds of deficit can be completed by prefix multiples. -/
private theorem forced_empty_pairs {A C : Finset ℕ} {n N q L X e : ℕ}
    (hq : q = leastNondivisor n) (he : e ∈ A) (heN : e ≤ N) (heq : ¬ q ∣ e)
    (hcount : C.card = 2 * q) (hX : (q - 1) * X ≤ n)
    (hroom : n ≤ L * (n - (q - 1) * X))
    (hC : ∀ y ∈ C, N < y ∧ 2 * y < n ∧ y ≤ X ∧ y ≡ e [MOD q] ∧ n ≤ L * (y - e))
    (hforbid : ∀ B ⊆ A \ multiplesInInterval N q, ∀ W : ℕ,
      (∑ b ∈ B, b) + W = n → q ∣ W → n ≤ L * W → False) :
    q < ((Finset.Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)).card := by
  have hq2 : 2 ≤ q := hq ▸ two_le_leastNondivisor n
  have outside (b : ℕ) (hb : N < b) : b ∉ multiplesInInterval N q := fun h =>
    hb.not_ge (Finset.mem_Icc.mp (multiplesInInterval_subset N (by omega) h)).2
  have hsub : C \ A ⊆ (Finset.Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A) := by
    intro y hy
    obtain ⟨hyC, hyA⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨hyN, hyn, _, hmod, hgap⟩ := hC y hyC
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hyN, by omega⟩, hyA, ?_⟩
    intro hny
    have he' : e ∉ multiplesInInterval N q := by
      intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact heq ⟨i, hi.symm⟩
    have hpair : {e, n - y} ⊆ A \ multiplesInInterval N q :=
      Finset.insert_subset (Finset.mem_sdiff.mpr ⟨he, he'⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hny, outside _ (by omega)⟩))
    apply hforbid _ hpair (y - e) _ ((Nat.modEq_iff_dvd' (by omega : e ≤ y)).mp hmod.symm) hgap
    rw [Finset.sum_pair (by omega : e ≠ n - y)]
    omega
  have hfew : (C ∩ A).card ≤ q - 2 := by
    apply nonmultiples_card_le hq
    · intro y hy hdiv
      have hmod := (hC y (Finset.mem_inter.mp hy).1).2.2.2.1
      exact heq (Nat.modEq_zero_iff_dvd.mp
        (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv)))
    intro B hB hcard hmod
    have hBA : B ⊆ A \ multiplesInInterval N q := by
      intro y hy
      obtain ⟨hyC, hyA⟩ := Finset.mem_inter.mp (hB hy)
      exact Finset.mem_sdiff.mpr ⟨hyA, outside _ (hC y hyC).1⟩
    have hsum : ∑ b ∈ B, b ≤ (q - 1) * X := by
      have hle : ∑ b ∈ B, b ≤ B.card * X := by
        simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul B (fun b => b) X
          (fun b hb => (hC b (Finset.mem_inter.mp (hB hb)).1).2.2.1)
      exact hle.trans (Nat.mul_le_mul_right _ (by omega))
    exact hforbid B hBA (n - ∑ b ∈ B, b) (Nat.add_sub_of_le (hsum.trans hX))
      ((Nat.modEq_iff_dvd' (hsum.trans hX)).mp hmod)
      (hroom.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hsum _)))
  have hsplit := Finset.card_sdiff_add_card_inter C A
  have hempty := Finset.card_le_card hsub
  omega

/-- A competing set at the complementary cutoff has the full set of
prefix multiples, and its remaining terms occupy every pair. -/
theorem outer_high_prefix {q k : ℕ} (hq : 2 ≤ q) (hk : 0 < k) :
    ∀ᶠ n in atTop, q = leastNondivisor n → ∀ N : ℕ, n ≤ k * N →
      (q - 1) * N + n / k ≤ n → 2 * N + 1 ≤ n →
      ∀ A ⊆ Finset.Icc 1 (n - N - 1), Avoids A n → n / 2 - N + N / q ≤ A.card →
        A ∩ Finset.Icc 1 N = multiplesInInterval N q ∧ A.card = n / 2 - N + N / q := by
  have hex : ∃ L : ℕ, 0 < L ∧ ∀ᶠ n in atTop, 3 ≤ q → ∀ N : ℕ, (q - 1) * N + n / k ≤ n →
      ∀ e : ℕ, e ≤ N → ∃ (X : ℕ) (C : Finset ℕ), C.card = 2 * q ∧
      (q - 1) * X ≤ n ∧ n ≤ L * (n - (q - 1) * X) ∧
      ∀ y ∈ C, N < y ∧ 2 * y < n ∧ y ≤ X ∧ y ≡ e [MOD q] ∧ n ≤ L * (y - e) := by
    by_cases hq3 : 3 ≤ q
    · obtain ⟨L, hL, hp⟩ := outer_progression hq3 hk
      exact ⟨L, hL, hp.mono fun _ h _ => h⟩
    · exact ⟨1, by decide, Eventually.of_forall fun _ h => (hq3 h).elim⟩
  obtain ⟨L, hL, hp⟩ := hex
  filter_upwards [outer_lower_exact hq hk, outer_forbid_prefix hq hk hL,
    outer_forbid_prefix hq hk (by decide : 0 < 2), hp] with n hl hf hf2 hprog
  intro heq N hlo hmargin hN A hA ha hcard
  let D := A ∩ Finset.Icc 1 N
  have hpairs := outer_pairs hN hA ha
  have hD : D ⊆ Finset.Icc 1 N := Finset.inter_subset_right
  have hDA : D ⊆ A := Finset.inter_subset_left
  have hav : Avoids D n := fun B hB =>
    ha B (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hB).trans hDA))
  have hmax : D.card ≤ N / q + q - 2 :=
    (le_intervalMaximumSize hD hav).trans_eq (hl heq N hlo hmargin)
  have hd : N / q ≤ D.card := by unfold D; omega
  have hsub : D ⊆ multiplesInInterval N q := by
    intro e he
    obtain ⟨he1, heN⟩ := Finset.mem_Icc.mp (hD he)
    by_contra h
    have hne : ¬ q ∣ e := by
      intro hdiv
      exact h (Finset.mem_image.mpr ⟨e / q, Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd he1 hdiv) (by omega), Nat.div_le_div_right heN⟩,
        Nat.mul_div_cancel' hdiv⟩)
    rcases eq_or_lt_of_le hq with hq2 | hq3
    · have hnd : ¬ q ∣ n := heq.symm ▸ leastNondivisor_not_dvd (by omega : 0 < n)
      apply hf2 heq N hlo hmargin D hD hd A hDA ha {e}
        (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hDA he, h⟩)) (n - e)
      · rw [Finset.sum_singleton]
        omega
      · rw [← hq2] at hne hnd ⊢
        omega
      · omega
    · obtain ⟨X, C, hcount, hX, hroom, hC⟩ := hprog hq3 N hmargin e heN
      have hgt := forced_empty_pairs heq (hDA he) heN hne hcount hX hroom hC
        (hf heq N hlo hmargin D hD hd A hDA ha)
      have hmax' : (A ∩ Finset.Icc 1 N).card ≤ N / q + q := hmax.trans (Nat.sub_le _ _)
      omega
  have hc := multiplesInInterval_card N (show 0 < q by omega)
  have hfix := Finset.eq_of_subset_of_card_le hsub (hc.le.trans hd)
  refine ⟨hfix, ?_⟩
  unfold D at hfix
  rw [hfix, hc] at hpairs
  omega

/-- At the complementary cutoff the multiples contribute N / q terms.
The remaining contribution is bounded by the number of pairs. -/
theorem outer_high {q k : ℕ} (hq : 2 ≤ q) (hk : 0 < k) :
    ∀ᶠ n in atTop, q = leastNondivisor n → ∀ N : ℕ, n ≤ k * N →
      (q - 1) * N + n / k ≤ n → 2 * N + 1 ≤ n →
      intervalMaximumSize (n - N - 1) n ≤ n / 2 - N + N / q := by
  filter_upwards [outer_high_prefix hq hk] with n hp
  intro heq N hlo hmargin hN
  apply intervalMaximumSize_le
  intro A hA ha
  by_contra! h
  exact h.ne (hp heq N hlo hmargin hN A hA ha h.le).2.symm

end Erdos361.Reciprocal
