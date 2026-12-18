module

public import Erdos361.Reciprocal.Lower
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Prime.Basic

/-!
# The complementary construction for the prime ramps

Write n = (p - 1)u. A positive term of label j lies strictly above j * u, except
for the single boundary term u. The strict terms form a monoid
after adjoining zero. Adding the boundary term to a positive member
preserves membership, so every omitted lower site has a safe partner.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Strict label thresholds are preserved by addition. -/
private def strictRampMonoid (n p u : ℕ) : AddSubmonoid ℕ where
  carrier := {x | x = 0 ∨ ∃ k : ℕ, k * u < x ∧ p ∣ x + k * n}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro x y (rfl | ⟨i, hi, hip⟩) (rfl | ⟨j, hj, hjp⟩)
    · exact Or.inl rfl
    · rw [zero_add]
      exact Or.inr ⟨j, hj, hjp⟩
    · rw [add_zero]
      exact Or.inr ⟨i, hi, hip⟩
    · refine Or.inr ⟨i + j, ?_, ?_⟩
      · rw [Nat.add_mul]
        exact Nat.add_lt_add hi hj
      · rw [Nat.add_mul, add_add_add_comm]
        exact dvd_add hip hjp

private theorem strictRampMonoid_avoids {n p u : ℕ} (hprime : Nat.Prime p)
    (hp : ¬ p ∣ n) (hu : (p - 1) * u = n) :
    n ∉ strictRampMonoid n p u := by
  rintro (hz | ⟨k, hk, hkp⟩)
  · exact hp (hz ▸ dvd_zero p)
  · have hd : p ∣ (k + 1) * n := by rw [Nat.succ_mul, Nat.add_comm]; exact hkp
    have hle := Nat.le_of_dvd (Nat.succ_pos k) ((hprime.dvd_mul.mp hd).resolve_right hp)
    have := Nat.mul_le_mul_right u (show p - 1 ≤ k by omega)
    omega

/-- Removing the boundary term leaves a sum in the strict monoid.
Adding it back only produces an exception when the remaining sum is zero. -/
private theorem strictRampMonoid_sum {n p u : ℕ} {B : Finset ℕ} (hd : p ∣ u + n)
    (hB : ∀ x ∈ B, x = u ∨ x ∈ strictRampMonoid n p u) :
    (∑ x ∈ B, x) = u ∨ (∑ x ∈ B, x) ∈ strictRampMonoid n p u := by
  by_cases hu : u ∈ B
  · have hmem : (∑ x ∈ B.erase u, x) ∈ strictRampMonoid n p u := by
      apply (strictRampMonoid n p u).sum_mem
      intro x hx
      obtain ⟨hne, hxB⟩ := Finset.mem_erase.mp hx
      exact (hB x hxB).resolve_left hne
    rw [← Finset.sum_erase_add _ (fun x => x) hu]
    rcases hmem with hz | ⟨k, hk, hkp⟩
    · exact Or.inl (by rw [hz, zero_add])
    · refine Or.inr (Or.inr ⟨k + 1, ?_, ?_⟩)
      · rw [Nat.succ_mul]
        omega
      · rw [Nat.succ_mul, add_add_add_comm]
        exact dvd_add hkp hd
  · right
    apply (strictRampMonoid n p u).sum_mem
    intro x hx
    exact (hB x hx).resolve_left (fun he => hu (he ▸ hx))

/-- A large selected partner cannot be completed, since its complement
is neither a monoid element nor the boundary term. -/
private theorem strict_ramp_high_avoids {n p u : ℕ} {A : Finset ℕ} (hprime : Nat.Prime p)
    (hp : ¬ p ∣ n) (hu : (p - 1) * u = n) (hlt : u < n) (hd : p ∣ u + n)
    (hA : ∀ x ∈ A, x = u ∨ x ∈ strictRampMonoid n p u ∨
      (n ≤ 2 * x ∧ n - x ≠ u ∧ n - x ∉ strictRampMonoid n p u)) :
    Avoids A n := by
  intro B hB hsum
  have hBA := Finset.mem_powerset.mp hB
  by_cases h : ∃ x ∈ B, n ≤ 2 * x ∧ n - x ≠ u ∧ n - x ∉ strictRampMonoid n p u
  · obtain ⟨x, hx, hx2, hxu, hxS⟩ := h
    have hrest : (∑ y ∈ B.erase x, y) = n - x := by
      have := (Finset.sum_erase_add _ (fun y => y) hx).trans hsum
      omega
    have hlow (y : ℕ) (hy : y ∈ B.erase x) : y = u ∨ y ∈ strictRampMonoid n p u := by
      obtain ⟨hne, hyB⟩ := Finset.mem_erase.mp hy
      have hle : y ≤ ∑ z ∈ B.erase x, z :=
        Finset.single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) hy
      exact (or_assoc.mpr (hA y (hBA hyB))).resolve_right (fun hu => by omega)
    have hmem := strictRampMonoid_sum hd hlow
    rw [hrest] at hmem
    exact hxS (hmem.resolve_left hxu)
  · have hlow (x : ℕ) (hx : x ∈ B) : x = u ∨ x ∈ strictRampMonoid n p u :=
      (or_assoc.mpr (hA x (hBA hx))).resolve_right (fun ht => h ⟨x, hx, ht⟩)
    have hmem := strictRampMonoid_sum hd hlow
    rw [hsum] at hmem
    exact strictRampMonoid_avoids hprime hp hu (hmem.resolve_left (by omega))

/-- A prefix on strict prime ramp classes, with the boundary term u
also permitted, extends to one member of every pair and the midpoint. -/
theorem strict_ramp_lower_high {n N p u : ℕ} {P : Finset ℕ} (hprime : Nat.Prime p)
    (hp : ¬ p ∣ n) (hu : (p - 1) * u = n) (hlo : u ≤ N) (hhi : 2 * N < n)
    (hsub : P ⊆ Finset.Icc 1 N)
    (hP : ∀ x ∈ P, x = u ∨ ∃ k : ℕ, k * u < x ∧ p ∣ x + k * n) :
    n / 2 - N + P.card ≤ intervalMaximumSize (n - N - 1) n := by
  classical
  have hd : p ∣ u + n := by
    have h : (p - 1).succ = p := Nat.sub_add_cancel hprime.one_le
    have he : u + n = p * u := by rw [← hu, Nat.add_comm, ← Nat.succ_mul, h]
    exact he ▸ dvd_mul_right p u
  let Y := Finset.Ioc N (n / 2)
  let pick (y : ℕ) := if y ∈ strictRampMonoid n p u then y else n - y
  let A := Y.image pick ∪ P
  have hpick (y : ℕ) (hy : y ∈ Y) : N < pick y ∧ pick y ≤ n - N - 1 ∧
      min (pick y) (n - pick y) = y := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hy
    unfold pick
    split <;> omega
  have hinj : Set.InjOn pick Y := by
    intro x hx y hy he
    rw [← (hpick x hx).2.2, ← (hpick y hy).2.2, he]
  have hd' : Disjoint (Y.image pick) P := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp hx
    exact (hpick y hyY).1.not_ge (Finset.mem_Icc.mp (hsub hy)).2
  have hsize : A.card = n / 2 - N + P.card := by
    rw [Finset.card_union_of_disjoint hd', Finset.card_image_of_injOn hinj, Nat.card_Ioc]
  have hA : A ⊆ Finset.Icc 1 (n - N - 1) := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hlo, hhi, _⟩ := hpick y hy
      exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
    · obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hsub h)
      exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
  rw [← hsize]
  apply le_intervalMaximumSize hA
  apply strict_ramp_high_avoids hprime hp hu (by omega) hd
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hylo, hyhi⟩ := Finset.mem_Ioc.mp hy
    unfold pick
    split
    · rename_i hmem
      exact Or.inr (Or.inl hmem)
    · rename_i hmem
      right
      right
      rw [Nat.sub_sub_self (by omega : y ≤ n)]
      exact ⟨by omega, by omega, hmem⟩
  · rcases hP x h with he | hk
    · exact Or.inl he
    · exact Or.inr (Or.inl (Or.inr hk))

end Erdos361.Reciprocal
