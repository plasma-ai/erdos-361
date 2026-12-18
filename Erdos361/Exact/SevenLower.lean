module

public import Erdos361.Reciprocal.Lower
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic

/-!
# A lower construction for the prime ramp modulo seven

Take every multiple of seven and the progression of step seven starting
at n / 6 - 14. Six terms of the progression already exceed the target.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A representation of n needs at least six nonmultiples. The four
possible terms below n / 6 + 14 reduce the sum by at most 70. -/
private theorem seven_avoids {n : ℕ} {A : Finset ℕ} (h60 : 60 ∣ n) (h7 : ¬ 7 ∣ n)
    (hA : ∀ x ∈ A, ¬ 7 ∣ x → 7 ∣ x + n ∧ ∃ i : ℕ, x + 14 = n / 6 + 7 * i) :
    Avoids A n := by
  intro B hB hsum
  let T := B.filter (fun x => ¬ 7 ∣ x)
  have hBA := Finset.mem_powerset.mp hB
  have hdiv : 7 ∣ ∑ x ∈ B, (x + if ¬ 7 ∣ x then n else 0) := by
    apply Finset.dvd_sum
    intro x hx
    split
    · rename_i h
      exact (hA x (hBA hx) h).1
    · omega
  rw [Finset.sum_add_distrib, hsum, ← Finset.sum_filter, Finset.sum_const,
    smul_eq_mul, Nat.add_comm, ← Nat.succ_mul] at hdiv
  have hcard : 6 ≤ T.card := by
    have h : 7 ∣ T.card + 1 := ((by decide : Nat.Prime 7).dvd_mul.mp hdiv).resolve_right h7
    omega
  have hterms (x : ℕ) (hx : x ∈ T) :
      n / 6 + 14 ≤ x + (if x = n / 6 - 14 then 28 else 0) +
        (if x = n / 6 - 7 then 21 else 0) + (if x = n / 6 then 14 else 0) +
        (if x = n / 6 + 7 then 7 else 0) := by
    obtain ⟨hxB, hx7⟩ := Finset.mem_filter.mp hx
    obtain ⟨i, hi⟩ := (hA x (hBA hxB) hx7).2
    split_ifs <;> omega
  have hbound := Finset.sum_le_sum hterms
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    Finset.sum_ite_eq', Finset.sum_ite_eq'] at hbound
  have hle : ∑ x ∈ T, x ≤ n :=
    (Finset.sum_le_sum_of_subset (f := fun x => x) (Finset.filter_subset _ B)).trans_eq hsum
  have := Nat.mul_le_mul_right (n / 6 + 14) hcard
  split_ifs at hbound <;> omega

/-- The two classes attain the lower count across the specified interval. -/
theorem third_join_seven_lower {n N : ℕ} (h60 : 60 ∣ n) (h7 : ¬ 7 ∣ n)
    (hlo : 20 * n ≤ 100 * N) (_hhi : 100 * N ≤ 32 * n) (hn : 100000 ≤ n) :
    N / 7 + ((N + n) / 7 - n / 6) + 3 ≤ intervalMaximumSize N n := by
  let M := multiplesInInterval N 7
  let R := (Finset.range ((N + n) / 7 - n / 6 + 3)).image fun i => n / 6 - 14 + 7 * i
  have hm (x : ℕ) (hx : x ∈ M) : 7 ∣ x := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact dvd_mul_right 7 i
  have hr (x : ℕ) (hx : x ∈ R) :
      x ∈ Finset.Icc 1 N ∧ 7 ∣ x + n ∧ ∃ i : ℕ, x + 14 = n / 6 + 7 * i := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp hi
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, i, by omega⟩
  have hd : Disjoint M R := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h1 := hm x hx
    have h2 := (hr x hy).2.1
    omega
  have hsize : (M ∪ R).card = N / 7 + ((N + n) / 7 - n / 6) + 3 := by
    have hinj : Function.Injective (fun i : ℕ => n / 6 - 14 + 7 * i) := by
      intro i j h
      dsimp at h
      omega
    rw [Finset.card_union_of_disjoint hd, show M.card = N / 7 from
      multiplesInInterval_card N (by decide), Finset.card_image_of_injective _ hinj,
      Finset.card_range, Nat.add_assoc]
  rw [← hsize]
  apply le_intervalMaximumSize (Finset.union_subset (multiplesInInterval_subset N (by decide))
    (fun _ hx => (hr _ hx).1))
  apply seven_avoids h60 h7
  intro x hx hx7
  exact (hr x ((Finset.mem_union.mp hx).resolve_left (fun h => hx7 (hm x h)))).2

/-- The count on the prime ramp below the join. -/
theorem seven_lower {n N : ℕ} (h60 : 60 ∣ n) (h7 : ¬ 7 ∣ n)
    (hlo : 20 * n ≤ 100 * N) (_hhi : 100 * N ≤ 31 * n) (hn : 100000 ≤ n) :
    N / 7 + ((N + n) / 7 - n / 6) + 3 ≤ intervalMaximumSize N n :=
  third_join_seven_lower h60 h7 hlo (_hhi.trans (Nat.mul_le_mul_right n (by decide))) hn

end Erdos361.Reciprocal
