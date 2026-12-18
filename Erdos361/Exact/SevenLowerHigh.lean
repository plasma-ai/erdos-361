module

public import Erdos361.Reciprocal.Lower
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic

/-!
# The complementary construction for the prime ramp modulo seven

A positive term of label j lies strictly above j * (n / 6), except
for the single boundary term n / 6. The strict terms form a monoid
after adjoining zero. Adding the boundary term to a positive member
preserves membership, so every omitted lower site has a safe partner.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Strict label thresholds are preserved by addition. -/
private def sevenMonoid (n : ℕ) : AddSubmonoid ℕ where
  carrier := {x | x = 0 ∨ ∃ k : ℕ, k * (n / 6) < x ∧ 7 ∣ x + k * n}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro x y (rfl | ⟨i, hi, hi7⟩) (rfl | ⟨j, hj, hj7⟩)
    · exact Or.inl rfl
    · rw [zero_add]
      exact Or.inr ⟨j, hj, hj7⟩
    · rw [add_zero]
      exact Or.inr ⟨i, hi, hi7⟩
    · refine Or.inr ⟨i + j, ?_, ?_⟩
      · rw [Nat.add_mul]
        exact Nat.add_lt_add hi hj
      · rw [Nat.add_mul, add_add_add_comm]
        exact dvd_add hi7 hj7

private theorem sevenMonoid_avoids {n : ℕ} (h60 : 60 ∣ n) (h7 : ¬ 7 ∣ n) :
    n ∉ sevenMonoid n := by
  rintro (hz | ⟨k, hk, hk7⟩)
  · omega
  · have hd : 7 ∣ (k + 1) * n := by rw [Nat.succ_mul, Nat.add_comm]; exact hk7
    have := ((by decide : Nat.Prime 7).dvd_mul.mp hd).resolve_right h7
    have := Nat.mul_le_mul_right (n / 6) (show 6 ≤ k by omega)
    omega

/-- Removing the boundary term leaves a sum in the strict monoid.
Adding it back only produces an exception when the remaining sum is zero. -/
private theorem sevenMonoid_sum {n : ℕ} {B : Finset ℕ} (h60 : 60 ∣ n)
    (hB : ∀ x ∈ B, x = n / 6 ∨ x ∈ sevenMonoid n) :
    (∑ x ∈ B, x) = n / 6 ∨ (∑ x ∈ B, x) ∈ sevenMonoid n := by
  by_cases hu : n / 6 ∈ B
  · have hmem : (∑ x ∈ B.erase (n / 6), x) ∈ sevenMonoid n := by
      apply (sevenMonoid n).sum_mem
      intro x hx
      obtain ⟨hne, hxB⟩ := Finset.mem_erase.mp hx
      exact (hB x hxB).resolve_left hne
    rw [← Finset.sum_erase_add _ (fun x => x) hu]
    rcases hmem with hz | ⟨k, hk, hk7⟩
    · exact Or.inl (by rw [hz, zero_add])
    · refine Or.inr (Or.inr ⟨k + 1, ?_, ?_⟩)
      · rw [Nat.succ_mul]
        omega
      · rw [Nat.succ_mul, add_add_add_comm]
        exact dvd_add hk7 (by omega)
  · right
    apply (sevenMonoid n).sum_mem
    intro x hx
    exact (hB x hx).resolve_left (fun he => hu (he ▸ hx))

/-- A large selected partner cannot be completed, since its complement
is neither a monoid element nor the boundary term. -/
private theorem seven_high_avoids {n : ℕ} {A : Finset ℕ} (h60 : 60 ∣ n) (h7 : ¬ 7 ∣ n)
    (hA : ∀ x ∈ A, x = n / 6 ∨ x ∈ sevenMonoid n ∨
      (n ≤ 2 * x ∧ n - x ≠ n / 6 ∧ n - x ∉ sevenMonoid n)) :
    Avoids A n := by
  intro B hB hsum
  have hBA := Finset.mem_powerset.mp hB
  by_cases h : ∃ x ∈ B, n ≤ 2 * x ∧ n - x ≠ n / 6 ∧ n - x ∉ sevenMonoid n
  · obtain ⟨x, hx, hx2, hx6, hxS⟩ := h
    have hrest : (∑ y ∈ B.erase x, y) = n - x := by
      have := (Finset.sum_erase_add _ (fun y => y) hx).trans hsum
      omega
    have hlow (y : ℕ) (hy : y ∈ B.erase x) : y = n / 6 ∨ y ∈ sevenMonoid n := by
      obtain ⟨hne, hyB⟩ := Finset.mem_erase.mp hy
      have hle : y ≤ ∑ z ∈ B.erase x, z :=
        Finset.single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) hy
      exact (or_assoc.mpr (hA y (hBA hyB))).resolve_right (fun hu => by omega)
    have hmem := sevenMonoid_sum h60 hlow
    rw [hrest] at hmem
    exact hxS (hmem.resolve_left hx6)
  · have hlow (x : ℕ) (hx : x ∈ B) : x = n / 6 ∨ x ∈ sevenMonoid n :=
      (or_assoc.mpr (hA x (hBA hx))).resolve_right (fun hu => h ⟨x, hx, hu⟩)
    have hmem := sevenMonoid_sum h60 hlow
    rw [hsum] at hmem
    exact sevenMonoid_avoids h60 h7 (hmem.resolve_left (by omega))

/-- The prefix and one choice from each complementary pair, including
the midpoint, attain the reflected count. -/
theorem third_join_seven_lower_high {n N : ℕ} (h60 : 60 ∣ n) (h7 : ¬ 7 ∣ n)
    (hlo : 20 * n ≤ 100 * N) (hhi : 100 * N ≤ 32 * n) (hn : 100000 ≤ n) :
    n / 2 - N + (N / 7 + ((N + n) / 7 - n / 6)) + 1 ≤ intervalMaximumSize (n - N - 1) n := by
  classical
  let M := multiplesInInterval N 7
  let R := (Finset.range ((N + n) / 7 - n / 6 + 1)).image fun i => n / 6 + 7 * i
  let Y := Finset.Ioc N (n / 2)
  let pick (y : ℕ) := if y ∈ sevenMonoid n then y else n - y
  let A := Y.image pick ∪ (M ∪ R)
  have hm (x : ℕ) (hx : x ∈ M) : 7 ∣ x := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact dvd_mul_right 7 i
  have hr (x : ℕ) (hx : x ∈ R) : x ∈ Finset.Icc 1 N ∧ 7 ∣ x + n ∧ n / 6 ≤ x := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp hi
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩
  have hsub : M ∪ R ⊆ Finset.Icc 1 N :=
    Finset.union_subset (multiplesInInterval_subset N (by decide)) (fun _ hx => (hr _ hx).1)
  have hd : Disjoint M R := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h1 := hm x hx
    have h2 := (hr x hy).2.1
    omega
  have hpick (y : ℕ) (hy : y ∈ Y) : N < pick y ∧ pick y ≤ n - N - 1 ∧
      min (pick y) (n - pick y) = y := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hy
    unfold pick
    split <;> omega
  have hinj : Set.InjOn pick Y := by
    intro x hx y hy he
    rw [← (hpick x hx).2.2, ← (hpick y hy).2.2, he]
  have hd' : Disjoint (Y.image pick) (M ∪ R) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp hx
    exact (hpick y hyY).1.not_ge (Finset.mem_Icc.mp (hsub hy)).2
  have hsize : A.card = n / 2 - N + (N / 7 + ((N + n) / 7 - n / 6)) + 1 := by
    have hinj' : Function.Injective (fun i : ℕ => n / 6 + 7 * i) := by
      intro i j h
      dsimp at h
      omega
    rw [Finset.card_union_of_disjoint hd', Finset.card_image_of_injOn hinj, Nat.card_Ioc,
      Finset.card_union_of_disjoint hd, show M.card = N / 7 from
      multiplesInInterval_card N (by decide), Finset.card_image_of_injective _ hinj',
      Finset.card_range, Nat.add_assoc, Nat.add_assoc]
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
  apply seven_high_avoids h60 h7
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
  · rcases Finset.mem_union.mp h with hm' | hr'
    · have hpos := (Finset.mem_Icc.mp (multiplesInInterval_subset N (by decide) hm')).1
      exact Or.inr (Or.inl (Or.inr ⟨0, by rw [zero_mul]; exact hpos, by simpa using hm x hm'⟩))
    · obtain ⟨_, hx7, hxu⟩ := hr x hr'
      rcases hxu.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl (Or.inr ⟨1, by simpa using h, by simpa using hx7⟩))

/-- The count on the prime ramp below the join. -/
theorem seven_lower_high {n N : ℕ} (h60 : 60 ∣ n) (h7 : ¬ 7 ∣ n)
    (hlo : 20 * n ≤ 100 * N) (hhi : 100 * N ≤ 31 * n) (hn : 100000 ≤ n) :
    n / 2 - N + (N / 7 + ((N + n) / 7 - n / 6)) + 1 ≤ intervalMaximumSize (n - N - 1) n :=
  third_join_seven_lower_high h60 h7 hlo (hhi.trans (Nat.mul_le_mul_right n (by decide))) hn

end Erdos361.Reciprocal
