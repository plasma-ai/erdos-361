module

public import Erdos361.Exact.FinalSwitchFloors
import Erdos361.Exact.ElevenRampEdge
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Choose

/-!
# The ramp modulo eleven above two fifths

For n = 10v take all strict progressions through label four or
five. Add v - 11 and v in label one and 2v in label two.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The three extra terms need allowances of 66, 11 and 22. -/
private def FinalElevenSite (v x : ℕ) : Prop :=
  ∃ j : ℕ, 11 ∣ x + j * (10 * v) ∧ j * (5 * v + 11) ≤ 5 * x +
    (if x = v - 11 then 66 else 0) + (if x = v then 11 else 0) +
    (if x = 2 * v then 22 else 0)

/-- A sum reaching 10v needs total label at least ten, so the
allowances fall short of the required 110. -/
private theorem final_eleven_avoids {v : ℕ} {A : Finset ℕ} (h11 : ¬ 11 ∣ 10 * v)
    (hA : ∀ x ∈ A, FinalElevenSite v x) : Avoids A (10 * v) := by
  intro B hB hsum
  choose! j hj hle using fun x (hx : x ∈ B) => hA x (Finset.mem_powerset.mp hB hx)
  have hd : 11 ∣ ∑ x ∈ B, (x + j x * (10 * v)) := Finset.dvd_sum hj
  rw [Finset.sum_add_distrib, hsum, ← Finset.sum_mul, Nat.add_comm, ← Nat.succ_mul] at hd
  have := ((by decide : Nat.Prime 11).dvd_mul.mp hd).resolve_right h11
  have hmin := Nat.mul_le_mul_right (5 * v + 11) (show 10 ≤ ∑ x ∈ B, j x by omega)
  have h := Finset.sum_le_sum hle
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_ite_eq',
    Finset.sum_ite_eq', Finset.sum_ite_eq'] at h
  split_ifs at h <;> omega

private theorem final_eleven_witness {v M l : ℕ} (h11 : ¬ 11 ∣ 10 * v)
    (hv : 100 ≤ v) (hM : 2 * v ≤ M) (hl : l ≤ 5) :
    finalRampCount 11 l M (10 * v) + 3 ≤ intervalMaximumSize M (10 * v) := by
  let C (j : ℕ) := (Finset.range ((M - j * v) / 11)).image fun i => j * v + 11 * (i + 1)
  let A := (Finset.range (l + 1)).biUnion C
  have hc {j x : ℕ} (hx : x ∈ C j) :
      j * v + 11 ≤ x ∧ x ≤ M ∧ x ≡ j * v [MOD 11] := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp hi
    unfold Nat.ModEq
    omega
  have hd : (Finset.range (l + 1) : Set ℕ).PairwiseDisjoint C := by
    intro i hi j hj hne
    have hi := Finset.mem_range.mp hi
    have hj := Finset.mem_range.mp hj
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hne (eleven_unique h11 (by omega) (by omega) ((hc hx).2.2.symm.trans (hc hy).2.2))
  have hcard : A.card = finalRampCount 11 l M (10 * v) := by
    unfold A finalRampCount
    rw [Finset.card_biUnion hd, show 10 * v / (11 - 1) = v by omega]
    apply Finset.sum_congr rfl
    intro j _
    have hinj : Function.Injective (fun i : ℕ => j * v + 11 * (i + 1)) := by
      intro i k heq
      dsimp at heq
      omega
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hnot {j x : ℕ} (hj : j ≤ 5) (hx : x ≤ j * v) (hm : x ≡ j * v [MOD 11]) :
      x ∉ A := by
    intro hxA
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hxA
    have := Finset.mem_range.mp hi
    obtain ⟨hlo, _, hi⟩ := hc hxi
    have hij := eleven_unique h11 (by omega) (by omega) (hi.symm.trans hm)
    subst i
    omega
  have ha : v - 11 ∉ A := hnot (by decide : 1 ≤ 5) (by omega) (by unfold Nat.ModEq; omega)
  have hb : v ∉ A := hnot (by decide : 1 ≤ 5) (by omega) (by rw [one_mul])
  have hc' : 2 * v ∉ A := hnot (by decide : 2 ≤ 5) le_rfl (Nat.ModEq.refl _)
  let S := insert (v - 11) (insert v (insert (2 * v) A))
  have hs : S.card = finalRampCount 11 l M (10 * v) + 3 := by
    unfold S
    rw [Finset.card_insert_of_notMem (by simp [ha, show v - 11 ≠ v by omega,
      show v - 11 ≠ 2 * v by omega]), Finset.card_insert_of_notMem
      (by simp [hb, show v ≠ 2 * v by omega]), Finset.card_insert_of_notMem hc', hcard]
  have hsub : S ⊆ Finset.Icc 1 M := by
    intro x hx
    simp only [S, Finset.mem_insert] at hx
    apply Finset.mem_Icc.mpr
    rcases hx with rfl | rfl | rfl | hx
    · omega
    · omega
    · omega
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hlo, hhi, _⟩ := hc hj
    omega
  rw [← hs]
  apply le_intervalMaximumSize hsub
  apply final_eleven_avoids h11
  intro x hx
  simp only [S, Finset.mem_insert] at hx
  rcases hx with rfl | rfl | rfl | hx
  · exact ⟨1, by omega, by split_ifs <;> omega⟩
  · exact ⟨1, by omega, by split_ifs <;> omega⟩
  · exact ⟨2, by omega, by split_ifs <;> omega⟩
  obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.mp hx
  have := Finset.mem_range.mp hj
  obtain ⟨hlo, _, hm⟩ := hc hx
  refine ⟨j, ?_, ?_⟩
  · rw [Nat.mul_left_comm j]
    unfold Nat.ModEq at hm
    omega
  · rw [Nat.mul_add, Nat.mul_left_comm j]
    split_ifs <;> omega

/-- The ramp contributes three extra terms at both cutoffs. -/
theorem final_eleven_lower {n M : ℕ} (hd : 420 ∣ n) (h11 : ¬ 11 ∣ n)
    (hn : 1000 ≤ n) (hl : 4 * n ≤ 10 * M) :
    finalRampCount 11 (if 5 * n ≤ 10 * M then 5 else 4) M n + 3 ≤ intervalMaximumSize M n := by
  obtain ⟨v, rfl⟩ := (show 10 ∣ n by omega)
  exact final_eleven_witness h11 (by omega) (by omega) (by split <;> decide)

end Erdos361.Reciprocal
