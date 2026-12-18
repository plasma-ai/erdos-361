module

public import Erdos361.Exact.ResidueUpper
import Erdos361.Exact.RestrictedSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Completing a residue with distinct multiples

For a set missing H integers in [1,V], the threshold 2(H + 2k) + 3
allows a sum to be split into k pair sums. Each choice leaves enough
room for the next pair even after removing both of its terms.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A dense interval supplies every sum in the stated range using k disjoint pairs. -/
theorem exists_dense_sum {A : Finset ℕ} {V k s : ℕ} (hA : A ⊆ Finset.Icc 1 V)
    (hlower : k * (2 * (V - A.card + 2 * k) + 3) ≤ s) (hupper : s ≤ k * V) :
    ∃ B ⊆ A, B.card = 2 * k ∧ ∑ b ∈ B, b = s := by
  induction k generalizing A s with
  | zero =>
    simp only [Nat.zero_mul, Nat.le_zero] at hupper
    exact ⟨∅, Finset.empty_subset _, by simp, by simp [hupper]⟩
  | succ k ih =>
    let T := 2 * (V - A.card + 2 * (k + 1)) + 3
    change (k + 1) * T ≤ s at hlower
    have hTV := Nat.le_of_mul_le_mul_left (hlower.trans hupper) (Nat.succ_pos k)
    rw [Nat.succ_mul] at hlower hupper
    let p := min V (s - k * T)
    have hp : T ≤ p := le_min hTV (by omega)
    have hpV : p ≤ V := min_le_left _ _
    obtain ⟨x, hx, y, hy, hxy, heq⟩ := exists_distinct_pair (s := p) hA
      (by unfold T at hTV; omega) (by unfold T at hp; omega) (fun _ _ => by omega)
    let C := (A.erase x).erase y
    have hCA : C ⊆ A := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hsize : A.card ≤ V := by simpa [Nat.card_Icc] using Finset.card_le_card hA
    have hT : 2 * (V - C.card + 2 * k) + 3 = T := by
      unfold C T
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
        Finset.card_erase_of_mem hx]
      omega
    have hmul := Nat.mul_le_mul_left k hTV
    obtain ⟨B, hB, hcard, hsum⟩ := ih (s := s - p) (hCA.trans hA)
      (by rw [hT]; unfold p; omega) (by unfold p; omega)
    have hyB : y ∉ B := fun h => (Finset.mem_erase.mp (hB h)).1 rfl
    have hxB : x ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hB h)).2).1 rfl
    have hx' : x ∉ insert y B := by simp [hxy, hxB]
    refine ⟨insert x (insert y B), Finset.insert_subset_iff.mpr
      ⟨hx, Finset.insert_subset_iff.mpr ⟨hy, hB.trans hCA⟩⟩, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hx', Finset.card_insert_of_notMem hyB, hcard]
      omega
    · rw [Finset.sum_insert hx', Finset.sum_insert hyB, hsum]
      unfold p at *
      omega

/-- If A contains q times a dense set C, any short exceptional sum in the
target residue can be completed to n. The two inequalities put every
possible deficit, after division by q, in the range of the pair lemma. -/
theorem residue_upper_of_dense {A C : Finset ℕ} {q N n V k : ℕ}
    (hq : q = leastNondivisor n) (hA : A ⊆ Finset.Icc 1 N) (havoid : Avoids A n)
    (hC : C ⊆ Finset.Icc 1 V) (hmul : ∀ x ∈ C, q * x ∈ A)
    (hlower : (q - 1) * N + q * (k * (2 * (V - C.card + 2 * k) + 3)) ≤ n)
    (hupper : n ≤ q * (k * V)) :
    A.card ≤ N / q + q - 2 := by
  have hpos : 0 < q := (show 0 < 2 by decide).trans_le (hq ▸ two_le_leastNondivisor n)
  apply residue_upper hq hA
  intro B hB hcard hmod
  have hBA := hB.trans (Finset.filter_subset _ A)
  have hsum : ∑ b ∈ B, b ≤ (q - 1) * N := by
    have h := Finset.sum_le_card_nsmul B (fun b => b) N
      (fun _ hb => (Finset.mem_Icc.mp (hA (hBA hb))).2)
    rw [smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right N (by omega))
  have hle : ∑ b ∈ B, b ≤ n := by omega
  obtain ⟨z, hz⟩ := (Nat.modEq_iff_dvd' hle).mp hmod
  obtain ⟨D, hD, _, hDz⟩ := exists_dense_sum (s := z) (k := k) hC
    (by apply Nat.le_of_mul_le_mul_left _ hpos; omega)
    (by apply Nat.le_of_mul_le_mul_left _ hpos; omega)
  have hDA : D.image (q * ·) ⊆ A := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    exact hmul d (hD hd)
  have hd : Disjoint B (D.image (q * ·)) := by
    refine Finset.disjoint_left.mpr fun b hb hmem => ?_
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hmem
    exact (Finset.mem_filter.mp (hB hb)).2 (dvd_mul_right q d)
  apply havoid (B ∪ D.image (q * ·)) (Finset.mem_powerset.mpr (Finset.union_subset hBA hDA))
  have hinj : Function.Injective (q * ·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hpos h
  rw [Finset.sum_union hd, Finset.sum_image hinj.injOn, ← Finset.mul_sum, hDz, ← hz,
    Nat.add_sub_of_le hle]

/-- Both reciprocal endpoints satisfy qN ≤ n ≤ k(N+1) when q ≤ k. Throughout this
range the dense core estimates suffice for the sharp upper bound. -/
theorem reciprocal_upper_of_dense {A C : Finset ℕ} {q N n k : ℕ}
    (hq : q = leastNondivisor n) (hqk : q ≤ k)
    (hlower : q * N ≤ n) (hupper : n ≤ k * (N + 1))
    (hA : A ⊆ Finset.Icc 1 N) (havoid : Avoids A n)
    (hC : C ⊆ Finset.Icc 1 (N / q)) (hmul : ∀ x ∈ C, q * x ∈ A)
    (hsize : 100 * k * k ≤ N / q) (hholes : 100 * k * (N / q - C.card) ≤ N / q) :
    A.card ≤ N / q + q - 2 := by
  have hq2 : 2 ≤ q := hq ▸ two_le_leastNondivisor n
  have hk : 1 ≤ k := by omega
  have hkk : k ≤ k * k := by simpa using Nat.mul_le_mul_right k hk
  have hP : 1 ≤ N / q := by linarith
  apply residue_upper_of_dense (k := 2 * k) hq hA havoid hC hmul
  · have hbudget : 2 * k * (2 * (N / q - C.card + 2 * (2 * k)) + 3) ≤ N / q := by
      linarith
    have hcost := (Nat.mul_le_mul_left q hbudget).trans (Nat.mul_div_le N q)
    have hqN : (q - 1) * N + N = q * N := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ q)]
    exact (Nat.add_le_add_left hcost _).trans (hqN.le.trans hlower)
  · have hN : N + 1 ≤ q * (N / q + 1) := by
      rw [Nat.mul_succ]
      have hmod := Nat.mod_lt N (by omega : 0 < q)
      have heq := Nat.mod_add_div N q
      omega
    calc
      n ≤ k * (N + 1) := hupper
      _ ≤ k * (q * (2 * (N / q))) := Nat.mul_le_mul_left k
        (hN.trans (Nat.mul_le_mul_left q (by omega)))
      _ = q * (2 * k * (N / q)) := by ring

end Erdos361.Reciprocal
