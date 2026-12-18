module

public import Erdos361.Exact.OuterPlateauDense
import all Erdos361.Exact.FourthLocalPlateauHighTop

/-!
# Empty pairs forced by a low term on the outer plateau

At each of the levels 2V and 3V, dense sums exclude the complements
of the first x sites and the last x sites themselves. Shifting by x
forces x empty pairs between them. Both levels stay away from the
multiples of U used for the lower boundary.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- A sum from the dense interval forbids a larger complementary term. -/
private theorem outer_low_exclude {m n U V T j y z : ℕ} {A : Finset ℕ}
    (ha : Avoids A n) (hH : m * (m * ((Ioc U V \ A).card + m)) ≤ T)
    (hj : 2 ≤ j) (hk : j ≤ m) (hy : V < y) (hz : y + z = n)
    (hl : j * U + T ≤ z) (hu : z + T ≤ j * V) : y ∉ A := by
  obtain ⟨S, hS, _, hsum⟩ := outer_plateau_dense hH hj hk hl hu
  have hnot : y ∉ S := fun h => hy.not_ge (mem_Ioc.mp (mem_inter.mp (hS h)).2).2
  intro h
  apply ha (insert y S) (mem_powerset.mpr (insert_subset h (hS.trans inter_subset_left)))
  rw [sum_insert hnot, hsum, hz]

/-- Shifting across jV gives x empty pairs, using j terms on the left
and m - j terms on the right. -/
private theorem outer_low_level {m n U V D T x j : ℕ} {A : Finset ℕ}
    (hm : 7 ≤ m) (hn : n = m * V) (hv : V = U + D) (hd : 1000 * T ≤ D)
    (ha : Avoids A n) (hH : m * (m * ((Ioc U V \ A).card + m)) ≤ T)
    (hx : x ∈ A) (hx0 : 0 < x) (hxT : x ≤ T) (hj : 2 ≤ j) (hj' : j ≤ 3) :
    x ≤ ((Icc (j * V - 2 * T) (j * V + 2 * T)).filter
      (fun y => y ∉ A ∧ n - y ∉ A)).card := by
  have hlo := Nat.mul_le_mul_right V hj
  have hhi := Nat.mul_le_mul_right V hj'
  have hn' := (Nat.mul_le_mul_right V hm).trans_eq hn.symm
  have hgap (k : ℕ) (hk : 2 ≤ k) : k * U + 2 * D ≤ k * V := by
    rw [hv, Nat.mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right D hk) _
  have hk : 2 ≤ m - j := by omega
  have hsum : j * V + (m - j) * V = n := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (show j ≤ m by omega), hn]
  apply fourth_high_shift ha hx (by omega) (by omega) (by omega)
  · intro y hl hu
    have := hgap j hj
    exact outer_low_exclude (z := y) ha hH hj (by omega) (by omega) (by omega)
      (by omega) (by omega)
  · intro y hl hu
    have := hgap (m - j) hk
    exact outer_low_exclude (z := n - y) ha hH hk (by omega) (by omega) (by omega)
      (by omega) (by omega)

/-- Together the two levels pay twice the low term outside the charges
for the lower boundary of the dense interval. -/
theorem outer_plateau_high_low {m n U V D N T x : ℕ} {A : Finset ℕ}
    (hm : 7 ≤ m) (hn : n = m * (m + 1) * D) (hu : U = m * D) (hv : V = (m + 1) * D)
    (hr : N ≤ U + V / 2) (ha : Avoids A n) (hT : 1000 * (m + 1) * T ≤ D)
    (hH : m * (m * ((Ioc U V \ A).card + m)) ≤ T)
    (hx : x ∈ A) (hx0 : 0 < x) (hxT : x ≤ T) :
    2 * x ≤ ((Ioc N (n / 2)).filter fun y =>
      (D ≤ y % U ∧ y % U + D ≤ U) ∧ y ∉ A ∧ n - y ∉ A).card := by
  have hnV : n = m * V := by rw [hv, hn, Nat.mul_assoc]
  have hUV : V = U + D := by rw [hv, hu, Nat.succ_mul]
  have hU := (Nat.mul_le_mul_right D hm).trans_eq hu.symm
  have hn' := (Nat.mul_le_mul_right V hm).trans_eq hnV.symm
  have hd : 1000 * T ≤ D := by
    rw [Nat.mul_assoc] at hT
    exact (Nat.mul_le_mul_left 1000 (Nat.le_mul_of_pos_left T (Nat.succ_pos m))).trans hT
  let F (j : ℕ) := (Icc (j * V - 2 * T) (j * V + 2 * T)).filter
    (fun y => y ∉ A ∧ n - y ∉ A)
  have hlevel (j : ℕ) (hl : 2 ≤ j) (hh : j ≤ 3) : x ≤ (F j).card :=
    outer_low_level hm hnV hUV hd ha hH hx hx0 hxT hl hh
  have hdis : Disjoint (F 2) (F 3) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    have := (mem_Icc.mp (mem_filter.mp hy).1).2
    have := (mem_Icc.mp (mem_filter.mp hy').1).1
    omega
  rw [two_mul]
  refine (Nat.add_le_add (hlevel 2 le_rfl (by decide)) (hlevel 3 (by decide) le_rfl)).trans ?_
  rw [← card_union_of_disjoint hdis]
  apply card_le_card
  intro y hy
  obtain ⟨j, hj, h⟩ : ∃ j, (j = 2 ∨ j = 3) ∧ y ∈ F j := by
    rcases mem_union.mp hy with h | h
    · exact ⟨2, Or.inl rfl, h⟩
    · exact ⟨3, Or.inr rfl, h⟩
  obtain ⟨hi, he⟩ := mem_filter.mp h
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hi
  have hcut : N < y ∧ y ≤ n / 2 := by rcases hj with rfl | rfl <;> omega
  have hgap : j * U + D ≤ y ∧ y + D ≤ j * U + U := by rcases hj with rfl | rfl <;> omega
  have hmod : y % U = y - j * U := by
    calc
      _ = (y - j * U + j * U) % U := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  exact mem_filter.mpr ⟨mem_Ioc.mpr hcut, ⟨by omega, by omega⟩, he⟩

end Erdos361.Reciprocal
