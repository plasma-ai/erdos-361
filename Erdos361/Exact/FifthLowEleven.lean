module

public import Erdos361.Reciprocal.Lower
import Erdos361.Exact.FifthLowProgression
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic

/-!
# The lower construction modulo eleven on the fifth band

Take the multiples of eleven and the progression of step eleven
starting at n / 10 - 44. Its ten smallest terms sum to n + 55.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A representation would require at least ten nonmultiples. -/
private theorem fifth_eleven_avoids {n : ℕ} {A : Finset ℕ} (hd : 420 ∣ n) (hp : ¬ 11 ∣ n)
    (hA : ∀ x ∈ A, ¬ 11 ∣ x → 11 ∣ x + n ∧ ∃ i : ℕ, x = n / 10 - 44 + 11 * i) :
    Avoids A n := by
  intro B hB hsum
  let T := B.filter (fun x => ¬ 11 ∣ x)
  have hBA := Finset.mem_powerset.mp hB
  have hdiv : 11 ∣ ∑ x ∈ B, (x + if ¬ 11 ∣ x then n else 0) := by
    apply Finset.dvd_sum
    intro x hx
    split
    · rename_i h
      exact (hA x (hBA hx) h).1
    · omega
  rw [Finset.sum_add_distrib, hsum, ← Finset.sum_filter, Finset.sum_const,
    smul_eq_mul, Nat.add_comm, ← Nat.succ_mul] at hdiv
  have hcard : 10 ≤ T.card := by
    have h : 11 ∣ T.card + 1 := ((by decide : Nat.Prime 11).dvd_mul.mp hdiv).resolve_right hp
    omega
  have hterms (x : ℕ) (hx : x ∈ T) : ∃ i : ℕ, x = n / 10 - 44 + 11 * i := by
    obtain ⟨hxB, hx11⟩ := Finset.mem_filter.mp hx
    exact (hA x (hBA hxB) hx11).2
  have hbound := fifth_low_progression hterms 9
  have hle : ∑ x ∈ T, x ≤ n :=
    (Finset.sum_le_sum_of_subset (f := fun x => x) (Finset.filter_subset _ B)).trans_eq hsum
  have := Nat.mul_le_mul_right (n / 10 - 44 + 11 * 9) hcard
  omega

/-- Starting four steps below n / 10 adds five sites to the strict count. -/
theorem fifth_eleven_lower {n N : ℕ} (hd : 420 ∣ n) (hp : ¬ 11 ∣ n)
    (_hn : 100000000 ≤ n) (hl : n / 6 + 1000 ≤ N) (_hu : 5 * N + 1000 ≤ n) :
    N / 11 + ((N + n) / 11 - n / 10) + 5 ≤ intervalMaximumSize N n := by
  let M := multiplesInInterval N 11
  let R := (Finset.range ((N + n) / 11 - n / 10 + 5)).image fun i => n / 10 - 44 + 11 * i
  have hm (x : ℕ) (hx : x ∈ M) : 11 ∣ x := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact dvd_mul_right 11 i
  have hr (x : ℕ) (hx : x ∈ R) :
      x ∈ Finset.Icc 1 N ∧ 11 ∣ x + n ∧ ∃ i : ℕ, x = n / 10 - 44 + 11 * i := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp hi
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, i, rfl⟩
  have hdis : Disjoint M R := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h1 := hm x hx
    have h2 := (hr x hy).2.1
    omega
  have hsize : (M ∪ R).card = N / 11 + ((N + n) / 11 - n / 10) + 5 := by
    have hinj : Function.Injective (fun i : ℕ => n / 10 - 44 + 11 * i) := by
      intro i j h
      dsimp at h
      omega
    rw [Finset.card_union_of_disjoint hdis, show M.card = N / 11 from
      multiplesInInterval_card N (by decide), Finset.card_image_of_injective _ hinj,
      Finset.card_range, Nat.add_assoc]
  rw [← hsize]
  apply le_intervalMaximumSize (Finset.union_subset (multiplesInInterval_subset N (by decide))
    (fun _ hx => (hr _ hx).1))
  apply fifth_eleven_avoids hd hp
  intro x hx hx11
  exact (hr x ((Finset.mem_union.mp hx).resolve_left (fun h => hx11 (hm x h)))).2

end Erdos361.Reciprocal
