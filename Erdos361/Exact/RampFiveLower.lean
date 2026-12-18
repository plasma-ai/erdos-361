module

public import Erdos361.Reciprocal.Lower
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic

/-!
# A lower construction for the prime ramp modulo five

Take every multiple of five and the progression of step five starting
at n / 4 - 5. Four terms of the progression already exceed the target.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Any representation of n requires at least four terms in the class
of -n modulo five. Distinctness allows only two below n / 4 + 5. -/
theorem ramp_five_avoids {n : ℕ} {A : Finset ℕ} (h12 : 12 ∣ n) (h5 : ¬ 5 ∣ n)
    (hA : ∀ x ∈ A, ¬ 5 ∣ x → 5 ∣ x + n ∧ ∃ i : ℕ, x + 5 = n / 4 + 5 * i) :
    Avoids A n := by
  intro B hB hsum
  let T := B.filter (fun x => ¬ 5 ∣ x)
  have hBA := Finset.mem_powerset.mp hB
  have hdiv : 5 ∣ ∑ x ∈ B, (x + if ¬ 5 ∣ x then n else 0) := by
    apply Finset.dvd_sum
    intro x hx
    split
    · rename_i h
      exact (hA x (hBA hx) h).1
    · omega
  rw [Finset.sum_add_distrib, hsum, ← Finset.sum_filter, Finset.sum_const,
    smul_eq_mul, Nat.add_comm, ← Nat.succ_mul] at hdiv
  have hcard : 4 ≤ T.card := by
    have h : 5 ∣ T.card + 1 := ((by decide : Nat.Prime 5).dvd_mul.mp hdiv).resolve_right h5
    omega
  have hterms (x : ℕ) (hx : x ∈ T) :
      n / 4 + 5 ≤ x + (if x = n / 4 - 5 then 10 else 0) + (if x = n / 4 then 5 else 0) := by
    obtain ⟨hxB, hx5⟩ := Finset.mem_filter.mp hx
    obtain ⟨i, hi⟩ := (hA x (hBA hxB) hx5).2
    split_ifs <;> omega
  have hbound := Finset.sum_le_sum hterms
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq'] at hbound
  have hle : ∑ x ∈ T, x ≤ n :=
    (Finset.sum_le_sum_of_subset (f := fun x => x) (Finset.filter_subset _ B)).trans_eq hsum
  have := Nat.mul_le_mul_right (n / 4 + 5) hcard
  split_ifs at hbound <;> omega

/-- The two classes attain the lower ramp count. -/
theorem ramp_five_lower_of_half {n N : ℕ} (h12 : 12 ∣ n) (h5 : ¬ 5 ∣ n)
    (hl : n / 4 + 20 ≤ N) (hu : 2 * N < n) :
    N / 5 + ((N + n) / 5 - n / 4) + 2 ≤ intervalMaximumSize N n := by
  let M := multiplesInInterval N 5
  let R := (Finset.range ((N + n) / 5 - n / 4 + 2)).image fun i => n / 4 - 5 + 5 * i
  have hm (x : ℕ) (hx : x ∈ M) : 5 ∣ x := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact dvd_mul_right 5 i
  have hr (x : ℕ) (hx : x ∈ R) :
      x ∈ Finset.Icc 1 N ∧ 5 ∣ x + n ∧ ∃ i : ℕ, x + 5 = n / 4 + 5 * i := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp hi
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, i, by omega⟩
  have hd : Disjoint M R := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h1 := hm x hx
    have h2 := (hr x hy).2.1
    omega
  have hsize : (M ∪ R).card = N / 5 + ((N + n) / 5 - n / 4) + 2 := by
    have hinj : Function.Injective (fun i : ℕ => n / 4 - 5 + 5 * i) := by
      intro i j h
      dsimp at h
      omega
    rw [Finset.card_union_of_disjoint hd, show M.card = N / 5 from
      multiplesInInterval_card N (by decide), Finset.card_image_of_injective _ hinj,
      Finset.card_range, Nat.add_assoc]
  rw [← hsize]
  apply le_intervalMaximumSize (Finset.union_subset (multiplesInInterval_subset N (by decide))
    (fun _ hx => (hr _ hx).1))
  apply ramp_five_avoids h12 h5
  intro x hx hx5
  exact (hr x ((Finset.mem_union.mp hx).resolve_left (fun h => hx5 (hm x h)))).2

/-- Specialization to the interval below one third. -/
theorem ramp_five_lower {n N : ℕ} (h12 : 12 ∣ n) (h5 : ¬ 5 ∣ n)
    (hl : n / 4 + 20 ≤ N) (hu : 3 * N < n) :
    N / 5 + ((N + n) / 5 - n / 4) + 2 ≤ intervalMaximumSize N n :=
  ramp_five_lower_of_half h12 h5 hl (by omega)

end Erdos361.Reciprocal
