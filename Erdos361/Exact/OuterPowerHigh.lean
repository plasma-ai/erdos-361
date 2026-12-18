module

public import Erdos361.Reciprocal.Lower
public import Mathlib.Order.Filter.AtTopBot.Basic
import Erdos361.Exact.OuterPowerHighProgression
import Erdos361.Exact.OuterPowerResidue
import Erdos361.Exact.OuterPairs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The reflected count for proper prime powers

A prefix nonmultiple would force too many empty complementary pairs.
The short residue bound applies to the selected lower partners, so
the required margin depends on q minus a common divisor of q and n.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- A progression has few selected terms, since a short residue sum
among them could be completed by prefix multiples. Every unselected
term in the progression has an unselected partner as well. -/
private theorem power_empty_pairs {A C : Finset ℕ} {n N q g L X e : ℕ}
    (hq : 2 ≤ q) (hnd : ¬ q ∣ n) (hd : ∀ d : ℕ, d ∣ q → d < q → d ∣ n)
    (hg : 0 < g) (hgq : g ∣ q) (hlt : g < q)
    (he : e ∈ A) (heN : e ≤ N) (heq : ¬ q ∣ e)
    (hcount : C.card = 2 * q) (hX : (q - g) * X ≤ n)
    (hroom : n ≤ L * (n - (q - g) * X))
    (hC : ∀ y ∈ C, N < y ∧ 2 * y < n ∧ y ≤ X ∧ y ≡ e [MOD q] ∧ n ≤ L * (y - e))
    (hforbid : ∀ B ⊆ A \ multiplesInInterval N q, ∀ W : ℕ,
      (∑ b ∈ B, b) + W = n → q ∣ W → n ≤ L * W → False) :
    q < ((Finset.Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)).card := by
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
    apply outer_power_nonmultiples_card_le hq hnd hd hg hgq (hd g hgq hlt)
    · intro y hy hdiv
      have hmod := (hC y (Finset.mem_inter.mp hy).1).2.2.2.1
      exact heq (Nat.modEq_zero_iff_dvd.mp
        (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv)))
    intro B hB hcard hmod
    have hBA : B ⊆ A \ multiplesInInterval N q := by
      intro y hy
      obtain ⟨hyC, hyA⟩ := Finset.mem_inter.mp (hB hy)
      exact Finset.mem_sdiff.mpr ⟨hyA, outside _ (hC y hyC).1⟩
    have hsum : ∑ b ∈ B, b ≤ (q - g) * X := by
      have hle : ∑ b ∈ B, b ≤ B.card * X := by
        simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul B (fun b => b) X
          (fun b hb => (hC b (Finset.mem_inter.mp (hB hb)).1).2.2.1)
      exact hle.trans (Nat.mul_le_mul_right X hcard)
    exact hforbid B hBA (n - ∑ b ∈ B, b) (Nat.add_sub_of_le (hsum.trans hX))
      ((Nat.modEq_iff_dvd' (hsum.trans hX)).mp hmod)
      (hroom.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hsum _)))
  have hsplit := Finset.card_sdiff_add_card_inter C A
  have hempty := Finset.card_le_card hsub
  omega

/-- A set attaining the reflected construction has all the prefix
multiples and no further prefix terms. The complementary pairs
supply the remaining terms exactly. -/
theorem outer_power_high {q g k : ℕ} (hq : 8 ≤ q) (hg : 0 < g) (hgq : g ∣ q)
    (hlt : g < q) (hb : 2 ≤ q - g) (hk : 0 < k) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ n in atTop, ¬ q ∣ n → (∀ d : ℕ, d ∣ q → d < q → d ∣ n) →
      ∀ N : ℕ, (q - g) * N + n / k ≤ n → 2 * N + 1 ≤ n →
      ∀ A ⊆ Finset.Icc 1 (n - N - 1), Avoids A n → n / 2 - N + N / q ≤ A.card →
        (A ∩ Finset.Icc 1 N).card ≤ N / q + q - 2 →
        (∀ B ⊆ A \ multiplesInInterval N q, ∀ W : ℕ,
          (∑ b ∈ B, b) + W = n → q ∣ W → n ≤ L * W → False) →
        A ∩ Finset.Icc 1 N = multiplesInInterval N q ∧ A.card = n / 2 - N + N / q := by
  have hq0 : 0 < q := (by decide : 0 < 8).trans_le hq
  obtain ⟨L, hL, hp⟩ := outer_power_progression hq0 hb hk
  refine ⟨L, hL, ?_⟩
  filter_upwards [hp] with n hprog
  intro hnd hd N hmargin hN A hA ha hcard hmax hf
  have hpairs := outer_pairs hN hA ha
  have hsub : A ∩ Finset.Icc 1 N ⊆ multiplesInInterval N q := by
    intro e he
    obtain ⟨heA, heI⟩ := Finset.mem_inter.mp he
    obtain ⟨he1, heN⟩ := Finset.mem_Icc.mp heI
    by_cases hdiv : q ∣ e
    · exact Finset.mem_image.mpr ⟨e / q, Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd he1 hdiv) hq0, Nat.div_le_div_right heN⟩,
        Nat.mul_div_cancel' hdiv⟩
    obtain ⟨X, C, hcount, hX, hroom, hC⟩ := hprog N hmargin e heN
    have hgt := power_empty_pairs (by omega) hnd hd hg hgq hlt heA heN hdiv hcount hX hroom hC hf
    have hmax' : (A ∩ Finset.Icc 1 N).card ≤ N / q + q := hmax.trans (Nat.sub_le _ _)
    omega
  have hc := multiplesInInterval_card N hq0
  have hfix := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [hfix, hc] at hpairs
  exact ⟨hfix, by omega⟩

end Erdos361.Reciprocal
