module

public import Erdos361.Reciprocal.GoodCore
public import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transfer an avoiding set to an additive submonoid -/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem length_mul_le_sum (L : ℕ) (xs : List ℕ) (hxs : ∀ x ∈ xs, L ≤ x) :
    xs.length * L ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hxs x (List.mem_cons_self ..)
    have htail := ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))
    rw [List.length_cons, Nat.succ_mul, List.sum_cons]
    omega

/-- Retain almost all of each avoiding set inside a submonoid omitting the
target. Removing terms through n / h forces any representation to use at
most h terms, so the good core converts it to a sum of distinct terms. -/
theorem exists_monoid_core (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ M ≤ n, ∀ A ⊆ Finset.Icc 1 M, Avoids A n →
      ∃ (S : AddSubmonoid ℕ) (B : Finset ℕ), n ∉ S ∧ B ⊆ A ∧
        (∀ x ∈ B, x ∈ S) ∧ (A.card : ℝ) ≤ B.card + ε * n := by
  obtain ⟨h, hh⟩ := exists_nat_gt (2 / ε)
  have hhpos : 0 < (h : ℝ) := (div_pos (by norm_num) hε).trans hh
  have hhn : 0 < h := by exact_mod_cast hhpos
  have hratio : 1 / (h : ℝ) ≤ ε / 2 := by
    apply (div_le_iff₀ hhpos).mpr
    nlinarith [(div_lt_iff₀ hε).mp hh]
  obtain ⟨N, _, hcore⟩ := exists_good_core h (1 / h) hhn (by positivity)
  refine ⟨N, ?_⟩
  intro n hn M hM A hA havoid
  obtain ⟨G, hGA, hcount, htransfer⟩ := hcore n hn M hM A hA
  let B := G \ Finset.Icc 1 (n / h)
  have hBG : B ⊆ G := Finset.sdiff_subset
  refine ⟨AddSubmonoid.closure (B : Set ℕ), B, ?_, hBG.trans hGA,
    fun _ hx => AddSubmonoid.subset_closure hx, ?_⟩
  · intro hmem
    obtain ⟨xs, hxs, hsum⟩ := AddSubmonoid.exists_list_of_mem_closure hmem
    have hlow : ∀ x ∈ xs, n / h + 1 ≤ x := by
      intro x hx
      have hxB : x ∈ B := hxs x hx
      have hxpos := (Finset.mem_Icc.mp (hA (hGA (hBG hxB)))).1
      have hxnot := (Finset.mem_sdiff.mp hxB).2
      simp only [Finset.mem_Icc, hxpos, true_and] at hxnot
      omega
    have hlen : xs.length ≤ h := by
      by_contra! hlen
      have hprod := Nat.mul_le_mul_right (n / h + 1) (Nat.le_of_lt hlen)
      have hdiv := (Nat.div_lt_iff_lt_mul hhn).mp (Nat.lt_succ_self (n / h))
      rw [Nat.mul_comm (n / h + 1) h] at hdiv
      have hsize := length_mul_le_sum _ _ hlow
      omega
    obtain ⟨T, hTA, _, hsumT⟩ := htransfer xs hlen (fun x hx => hBG (hxs x hx))
    exact havoid T (Finset.mem_powerset.mpr hTA) (hsumT.trans hsum)
  · have hcost : (A.card : ℝ) ≤ G.card + (1 / (h : ℝ)) * n := by
      simpa using (Rat.cast_le (K := ℝ)).mpr hcount
    have htrim : G.card ≤ B.card + n / h := by
      simpa [B, Nat.card_Icc] using
        (Finset.card_le_card_sdiff_add_card (s := G) (t := Finset.Icc 1 (n / h)))
    have htrim' : (G.card : ℝ) ≤ B.card + ((n / h : ℕ) : ℝ) := by exact_mod_cast htrim
    have hdiv : ((n / h : ℕ) : ℝ) ≤ (n : ℝ) / h := Nat.cast_div_le
    rw [show (n : ℝ) / h = (1 / (h : ℝ)) * n by ring] at hdiv
    linarith [mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg n)]

end Erdos361.Reciprocal
