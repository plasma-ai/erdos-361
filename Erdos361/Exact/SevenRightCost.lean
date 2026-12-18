module

public import Erdos361.Certificates.Dense.Sound
import Erdos361.Certificates.Row17Dense.Sound
import Erdos361.Exact.SevenRightCostCheck
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The dense equality case at thirteen thirty-sixths -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

open Certificates SevenRight

/-- A word of repeated labels bounds the cost from below in units of
one thirty-sixth, rounded down to an integer. -/
private theorem repeat_cost {d b r : ℕ} {E : Finset ℕ} {w : ℕ → ℝ} (hr : r ∈ E)
    (hn : 0 ≤ w r)
    (hword : ∀ word : List ℕ, (∀ x ∈ word, x ∈ E) → word.sum % d = b → 1 ≤ (word.map w).sum) :
    (cost d b r : ℝ) ≤ 36 * w r := by
  unfold cost
  cases hh : Dense.Kernel.firstHit d b r with
  | none => simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 36) hn
  | some k =>
    rw [Dense.Kernel.firstHit_eq] at hh
    have hp : 0 < k := by
      have := List.mem_range'_1.mp (List.mem_of_find?_eq_some hh)
      omega
    have hit : k * r % d = b := Nat.eq_of_beq_eq_true
      (List.find?_some (p := fun h => h * r % d == b) (a := k) hh)
    have hw := hword (List.replicate k r) (fun x hx => by
      simpa [List.eq_of_mem_replicate hx] using hr) (by simpa [nsmul_eq_mul] using hit)
    simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul] at hw
    have hdiv : (k : ℝ) * ((36 / k : ℕ) : ℝ) ≤ 36 := by
      exact_mod_cast Nat.mul_div_le 36 k
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k by exact_mod_cast hp)
    change (k : ℝ) * ((36 / k : ℕ) : ℝ) ≤ k * (36 * w r)
    linarith only [hdiv, hw]

/-- At equality the total slack covers each deficit of a missing pair.
Only a repeated label can use that slack twice. -/
private theorem cost_not_rejected {d b : ℕ} {E : Finset ℕ} {w : ℕ → ℝ}
    (hn : ∀ r ∈ E, 0 ≤ w r)
    (hword : ∀ word : List ℕ, (∀ r ∈ word, r ∈ E) → word.sum % d = b → 1 ≤ (word.map w).sum)
    (hpair : ∀ x ∈ E, ∀ y ∈ E, (x + y) % d ∉ insert 0 E → 13 / 36 ≤ w x + w y)
    (hsum : ∑ r ∈ E, w r = ((E.card : ℝ) + 1) * (13 / 36) - (d : ℝ) / 12) :
    reject d b (E.sort (· ≤ ·)) ≠ true := by
  let x (r : ℕ) := 36 * w r - (cost d b r : ℝ)
  have hx : ∀ r ∈ E, 0 ≤ x r :=
    fun r hr => sub_nonneg.mpr (repeat_cost hr (hn r hr) hword)
  have htotal : ∑ r ∈ E, x r + (3 * (d : ℝ) + ∑ r ∈ E, (cost d b r : ℝ)) =
      13 * ((E.card : ℝ) + 1) := by
    simp only [x, sum_sub_distrib, ← mul_sum, hsum]
    ring
  intro h
  simp only [reject, length_sort, ← List.sum_toFinset _ (sort_nodup E (· ≤ ·)),
    sort_toFinset, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, Dense.Kernel.mem_iff, List.mem_cons, mem_sort] at h
  rcases h with h | ⟨i, hi, j, hj, hmiss, h⟩
  · have h' := (Nat.cast_lt (α := ℝ)).mpr h
    push_cast at h'
    linarith only [htotal, h', sum_nonneg hx]
  have hp := hpair i hi j hj (by simpa only [mem_insert] using hmiss)
  split at h
  · subst j
    have h' := (Nat.cast_lt (α := ℝ)).mpr (of_decide_eq_true h)
    push_cast at h'
    have hle := single_le_sum hx hi
    unfold x at hle htotal
    linarith only [htotal, h', hp, hle]
  · rename_i hij
    have h' := (Nat.cast_lt (α := ℝ)).mpr (of_decide_eq_true h)
    push_cast at h'
    have hsub : ({i, j} : Finset ℕ) ⊆ E := insert_subset hi (singleton_subset_iff.mpr hj)
    have hle := sum_le_sum_of_subset_of_nonneg hsub (fun r hr _ => hx r hr)
    rw [sum_pair hij] at hle
    unfold x at hle htotal
    linarith only [htotal, h', hp, hle]

/-- Dense-prefix equality at the join forces the order-seven quotient. -/
theorem seven_right_cost {d b : ℕ} (hd₀ : 7 ≤ d) (hd₁ : d ≤ 20) (hndvd : ¬ d ∣ 60)
    (hb₀ : 0 < b) (hb₁ : b < d) (hbdiv : b ∣ d) (hgcd : d.gcd 60 ∣ b)
    {E : Finset ℕ} (hE : E ⊆ Finset.Ioo 0 d)
    (homit : ∀ x ∈ insert 0 E, ∀ y ∈ insert 0 E, (x + y) % d ≠ b)
    {w : ℕ → ℝ} (hn : ∀ r ∈ E, 0 ≤ w r)
    (hword : ∀ word : List ℕ, (∀ r ∈ word, r ∈ E) → word.sum % d = b → 1 ≤ (word.map w).sum)
    (hpair : ∀ x ∈ E, ∀ y ∈ E, (x + y) % d ∉ insert 0 E → 13 / 36 ≤ w x + w y)
    (hsum : ∑ r ∈ E, w r = ((E.card : ℝ) + 1) * (13 / 36) - (d : ℝ) / 12)
    (hle : ∑ r ∈ E, w r ≤ 1 / 2) : d = 7 := by
  by_contra hd
  let L := E.sort (· ≤ ·)
  have hsorted : L.Pairwise (· < ·) := Dense.sort_pairwise E
  have hgen := Row17Dense.mem_level (d := d) (b := b) L hsorted
    (fun x hx => mem_Ioo.mp (hE (Finset.mem_sort _ |>.mp hx)))
    (fun x hx y hy => homit x (by simpa only [L, List.mem_cons, mem_sort, mem_insert] using hx)
      y (by simpa only [L, List.mem_cons, mem_sort, mem_insert] using hy))
  have hlen : L.length = E.card := length_sort _
  have hlo : 3 * d ≤ 13 * (L.length + 1) := by
    rw [hlen]
    exact_mod_cast (show 3 * (d : ℝ) ≤ 13 * ((E.card : ℝ) + 1) by
      linarith only [hsum, sum_nonneg hn])
  have hhi : 13 * (L.length + 1) ≤ 3 * d + 18 := by
    rw [hlen]
    exact_mod_cast (show 13 * ((E.card : ℝ) + 1) ≤ 3 * (d : ℝ) + 18 by
      linarith only [hsum, hle])
  have hcheck := check_all (by omega) hd₁ hndvd hb₀ hb₁ hbdiv hgcd hlo hhi
  exact cost_not_rejected hn hword hpair hsum (List.all_eq_true.mp hcheck L hgen)

end Erdos361.Reciprocal
