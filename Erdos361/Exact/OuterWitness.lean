module

public import Erdos361.Reciprocal.Lower
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A complementary construction at the upper cutoff

Take the multiples of q through N. For each y from N + 1 through n / 2,
select y if it is a multiple of q and n - y otherwise. At the midpoint
the two choices agree.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A nonmultiple must lie in the upper half and have a nonmultiple
complement. Two distinct such terms exceed the target. -/
private theorem outer_avoids {A : Finset ℕ} {q n : ℕ} (hqn : ¬ q ∣ n)
    (hA : ∀ x ∈ A, ¬ q ∣ x → n ≤ 2 * x ∧ ¬ q ∣ n - x) :
    Avoids A n := by
  intro B hB hsum
  have hBA := Finset.mem_powerset.mp hB
  obtain ⟨x, hx, hxq⟩ : ∃ x ∈ B, ¬ q ∣ x := by
    by_contra! h
    exact hqn (hsum ▸ Finset.dvd_sum h)
  obtain ⟨hx2, hcomp⟩ := hA x (hBA hx) hxq
  have hrest : (∑ y ∈ B.erase x, y) + x = n :=
    (Finset.sum_erase_add _ (fun y => y) hx).trans hsum
  apply hcomp
  rw [show n - x = ∑ y ∈ B.erase x, y by omega]
  apply Finset.dvd_sum
  intro y hy
  by_contra h
  obtain ⟨hne, hyB⟩ := Finset.mem_erase.mp hy
  have hy2 := (hA y (hBA hyB) h).1
  have hle : y ≤ ∑ z ∈ B.erase x, z :=
    Finset.single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) hy
  omega

/-- The prefix multiples and one representative of each complementary
pair attain the lower bound at the reflected cutoff. -/
theorem outer_witness {q N n : ℕ} (hqn : ¬ q ∣ n) (hN : 2 * N + 1 ≤ n) :
    n / 2 - N + N / q ≤ intervalMaximumSize (n - N - 1) n := by
  let P := multiplesInInterval N q
  let Y := Finset.Ioc N (n / 2)
  let pick (y : ℕ) := if q ∣ y then y else n - y
  let A := Y.image pick ∪ P
  have hpick (y : ℕ) (hy : y ∈ Y) : N < pick y ∧ pick y ≤ n - N - 1 ∧
      min (pick y) (n - pick y) = y := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hy
    unfold pick
    split <;> omega
  have hinj : Set.InjOn pick Y := by
    intro x hx y hy he
    rw [← (hpick x hx).2.2, ← (hpick y hy).2.2, he]
  have hP : P ⊆ Finset.Icc 1 N ∧ P.card = N / q := by
    by_cases hq : q = 0
    · simp [P, hq, multiplesInInterval]
    exact ⟨multiplesInInterval_subset _ (Nat.pos_of_ne_zero hq),
      multiplesInInterval_card _ (Nat.pos_of_ne_zero hq)⟩
  have hd : Disjoint (Y.image pick) P := by
    apply Finset.disjoint_left.mpr
    intro x hx hxp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact (hpick y hy).1.not_ge (Finset.mem_Icc.mp (hP.1 hxp)).2
  have hcard : A.card = n / 2 - N + N / q := by
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn hinj, hP.2, Nat.card_Ioc]
  have hsub : A ⊆ Finset.Icc 1 (n - N - 1) := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hlo, hhi, _⟩ := hpick y hy
      exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
    · obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hP.1 h)
      exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
  rw [← hcard]
  apply le_intervalMaximumSize hsub
  apply outer_avoids hqn
  intro x hx hxq
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    have hyq : ¬ q ∣ y := fun h => hxq (by simp [pick, h])
    have hy2 := (Finset.mem_Ioc.mp hy).2
    rw [show pick y = n - y by simp [pick, hyq], Nat.sub_sub_self (by omega : y ≤ n)]
    exact ⟨by omega, hyq⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact (hxq (dvd_mul_right q i)).elim

end Erdos361.Reciprocal
