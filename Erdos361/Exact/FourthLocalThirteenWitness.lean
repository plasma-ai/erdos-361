module

public import Erdos361.Exact.FinalSwitchFloors
import all Erdos361.Exact.ThirteenSideLower
import Erdos361.Exact.FifthThirteenEdgeLabels
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Order-thirteen witnesses in the fourth band -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- At thirteen units per label, the four added sites cost 130.
The first site of label two costs another thirteen. -/
private theorem fourth_local_thirteen_short {v : ℕ} {A : Finset ℕ} (h13 : ¬ 13 ∣ 12 * v)
    (hv : 100 ≤ v)
    (hA : ∀ x ∈ A, x = v - 39 ∨ x = v - 26 ∨ x = v - 13 ∨ x = v ∨
      ∃ j ≤ 2, j * v + 13 ≤ x ∧ x ≡ j * v [MOD 13]) :
    Avoids A (12 * v) := by
  let f (x : ℕ) := (if x = v - 39 then 52 else 0) + (if x = v - 26 then 39 else 0) +
    (if x = v - 13 then 26 else 0) + (if x = v then 13 else 0) +
    (if x = 2 * v + 13 then 13 else 0)
  apply thirteen_side_avoids (d := 13) h13 f
  · intro x hx
    rcases hA x hx with rfl | rfl | rfl | rfl | ⟨j, hj, hx, hm⟩
    · exact ⟨1, by omega, by simp only [f, ↓reduceIte]; omega⟩
    · exact ⟨1, by omega, by simp only [f, ↓reduceIte]; omega⟩
    · exact ⟨1, by omega, by simp only [f, ↓reduceIte]; omega⟩
    · exact ⟨1, by omega, by simp only [f, ↓reduceIte]; omega⟩
    refine ⟨j, ?_, ?_⟩
    · rw [Nat.mul_left_comm j]
      unfold Nat.ModEq at hm
      omega
    · rw [Nat.mul_add]
      rcases (show j ≤ 1 ∨ j = 2 by omega) with h | rfl
      · omega
      · by_cases h : x = 2 * v + 13
        · simp only [f, h, ↓reduceIte]
          omega
        · unfold Nat.ModEq at hm
          omega
  · intro B _
    have h (x k : ℕ) : (if x ∈ B then k else 0) ≤ k := by split <;> omega
    have := h (v - 39) 52
    have := h (v - 26) 39
    have := h (v - 13) 26
    have := h v 13
    have := h (2 * v + 13) 13
    simp only [f, Finset.sum_add_distrib, Finset.sum_ite_eq']
    omega

/-- Of the three largest exceptional sites, at most one can occur
in a representation. Its cost plus the two smaller costs is at most 11. -/
private theorem fourth_local_thirteen_long {v : ℕ} {A : Finset ℕ} (h13 : ¬ 13 ∣ 12 * v)
    (hv : 100 ≤ v) (hA : ∀ x ∈ A, x = v ∨ x = 2 * v ∨ x = 6 * v ∨ x = 7 * v ∨ x = 8 * v ∨
      ∃ j ≤ 9, j * v + 13 ≤ x ∧ x ≡ j * v [MOD 13]) :
    Avoids A (12 * v) := by
  let f (x : ℕ) := (if x = v then 1 else 0) + (if x = 2 * v then 2 else 0) +
    (if x = 6 * v then 6 else 0) + (if x = 7 * v then 7 else 0) + (if x = 8 * v then 8 else 0)
  apply thirteen_side_avoids (d := 1) h13 f
  · intro x hx
    rcases hA x hx with rfl | rfl | rfl | rfl | rfl | ⟨j, hj, hx, hm⟩
    · exact ⟨1, by omega, by simp only [f, ↓reduceIte]; omega⟩
    · exact ⟨2, by omega, by simp only [f, ↓reduceIte]; omega⟩
    · exact ⟨6, by omega, by simp only [f, ↓reduceIte]; omega⟩
    · exact ⟨7, by omega, by simp only [f, ↓reduceIte]; omega⟩
    · exact ⟨8, by omega, by simp only [f, ↓reduceIte]; omega⟩
    refine ⟨j, ?_, ?_⟩
    · rw [Nat.mul_left_comm j]
      unfold Nat.ModEq at hm
      omega
    · rw [Nat.mul_add, Nat.mul_one]
      omega
  · intro B hsum
    have hpair {x y : ℕ} (hx : x ∈ B) (hy : y ∈ B) (hne : x ≠ y) : x + y ≤ 12 * v := by
      have hsub : ({x, y} : Finset ℕ) ⊆ B :=
        Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
      have h := Finset.sum_le_sum_of_subset (f := fun x => x) hsub
      rwa [Finset.sum_pair hne, hsum] at h
    simp only [f, Finset.sum_add_distrib, Finset.sum_ite_eq']
    by_cases h₆ : 6 * v ∈ B
    · have h₇ : 7 * v ∉ B := fun h => by have := hpair h₆ h (by omega); omega
      have h₈ : 8 * v ∉ B := fun h => by have := hpair h₆ h (by omega); omega
      rw [ite_eq_left h₆, ite_eq_right h₇, ite_eq_right h₈]
      split_ifs <;> omega
    rw [ite_eq_right h₆]
    by_cases h₇ : 7 * v ∈ B
    · have h₈ : 8 * v ∉ B := fun h => by have := hpair h₇ h (by omega); omega
      rw [ite_eq_left h₇, ite_eq_right h₈]
      split_ifs <;> omega
    rw [ite_eq_right h₇]
    split_ifs <;> omega

/-- The two shift vectors are (4,0) and (1,1,0,0,0,1,1,1,0). -/
theorem fourth_local_thirteen_witness {v M l : ℕ} (h13 : ¬ 13 ∣ 12 * v)
    (hv : 100 ≤ v) (hl : l = 2 ∨ l = 9) (hM : l * v ≤ M) :
    ∃ A ⊆ Finset.Icc 1 M, Avoids A (12 * v) ∧
      A.card = finalRampCount 13 l M (12 * v) + (if l = 2 then 4 else 5) := by
  let C (j : ℕ) := (Finset.range ((M - j * v) / 13)).image fun i => j * v + 13 * (i + 1)
  let A := (Finset.range (l + 1)).biUnion C
  have hc {j x : ℕ} (hx : x ∈ C j) :
      j * v + 13 ≤ x ∧ x ≤ M ∧ x ≡ j * v [MOD 13] := by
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
    exact hne (fifth_thirteen_unique h13 (by omega) (by omega) ((hc hx).2.2.symm.trans (hc hy).2.2))
  have hcard : A.card = finalRampCount 13 l M (12 * v) := by
    unfold A finalRampCount
    rw [Finset.card_biUnion hd, show 12 * v / (13 - 1) = v by omega]
    apply Finset.sum_congr rfl
    intro j _
    have hinj : Function.Injective (fun i : ℕ => j * v + 13 * (i + 1)) := by
      intro i k heq
      dsimp at heq
      omega
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hnot {j x : ℕ} (hj : j ≤ 9) (hx : x ≤ j * v) (hm : x ≡ j * v [MOD 13]) :
      x ∉ A := by
    intro hxA
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hxA
    have := Finset.mem_range.mp hi
    obtain ⟨hlo, _, hi⟩ := hc hxi
    have hij := fifth_thirteen_unique h13 (by omega) (by omega) (hi.symm.trans hm)
    subst i
    omega
  have h1 : v ∉ A := hnot (by decide : 1 ≤ 9) (by omega) (by rw [one_mul])
  have h2 : 2 * v ∉ A := hnot (by decide : 2 ≤ 9) le_rfl (Nat.ModEq.refl _)
  have hsub : A ⊆ Finset.Icc 1 M := by
    intro x hx
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hlo, hhi, _⟩ := hc hj
    exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
  have hsite (x : ℕ) (hx : x ∈ A) : ∃ j ≤ l, j * v + 13 ≤ x ∧ x ≡ j * v [MOD 13] := by
    obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.mp hx
    exact ⟨j, Nat.le_of_lt_succ (Finset.mem_range.mp hj), (hc hx).1, (hc hx).2.2⟩
  rcases hl with rfl | rfl
  · have hc₃ : v - 39 ∉ A := hnot (by decide : 1 ≤ 9) (by omega) (by unfold Nat.ModEq; omega)
    have ha : v - 26 ∉ A := hnot (by decide : 1 ≤ 9) (by omega) (by unfold Nat.ModEq; omega)
    have hb : v - 13 ∉ A := hnot (by decide : 1 ≤ 9) (by omega) (by unfold Nat.ModEq; omega)
    let B := insert (v - 39) (insert (v - 26) (insert (v - 13) (insert v A)))
    refine ⟨B, ?_, fourth_local_thirteen_short h13 hv ?_, ?_⟩
    · intro x hx
      simp only [B, Finset.mem_insert] at hx
      rcases hx with h | h | h | h | h <;>
        first | exact hsub h | exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro x hx
      simp only [B, Finset.mem_insert] at hx
      exact hx.imp_right fun h => h.imp_right fun h =>
        h.imp_right fun h => h.imp_right (hsite x)
    · simp [B, Finset.card_insert_of_notMem, hc₃, ha, hb, h1, hcard,
        show v - 39 ≠ v - 26 by omega, show v - 39 ≠ v - 13 by omega,
        show v - 39 ≠ v by omega, show v - 26 ≠ v - 13 by omega,
        show v - 26 ≠ v by omega, show v - 13 ≠ v by omega]
  · have h6 : 6 * v ∉ A := hnot (by decide : 6 ≤ 9) le_rfl (Nat.ModEq.refl _)
    have h7 : 7 * v ∉ A := hnot (by decide : 7 ≤ 9) le_rfl (Nat.ModEq.refl _)
    have h8 : 8 * v ∉ A := hnot (by decide : 8 ≤ 9) le_rfl (Nat.ModEq.refl _)
    let B := insert v (insert (2 * v) (insert (6 * v) (insert (7 * v) (insert (8 * v) A))))
    refine ⟨B, ?_, fourth_local_thirteen_long h13 hv ?_, ?_⟩
    · intro x hx
      simp only [B, Finset.mem_insert] at hx
      rcases hx with h | h | h | h | h | h <;>
        first | exact hsub h | exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro x hx
      simp only [B, Finset.mem_insert] at hx
      exact hx.imp_right fun h => h.imp_right fun h => h.imp_right fun h =>
        h.imp_right fun h => h.imp_right (hsite x)
    · simp [B, Finset.card_insert_of_notMem, h1, h2, h6, h7, h8, hcard,
        show v ≠ 2 * v by omega, show v ≠ 6 * v by omega, show v ≠ 7 * v by omega,
        show v ≠ 8 * v by omega, show 2 * v ≠ 6 * v by omega, show 2 * v ≠ 7 * v by omega,
        show 2 * v ≠ 8 * v by omega, show 6 * v ≠ 7 * v by omega, show 6 * v ≠ 8 * v by omega,
        show 7 * v ≠ 8 * v by omega]

/-- The two constructions give the fourth-band prime lower bounds. -/
theorem fourth_local_thirteen_lower {n M l : ℕ} (hd : 4620 ∣ n) (h13 : ¬ 13 ∣ n)
    (hn : 1200 ≤ n) (hl : l = 2 ∨ l = 9) (hM : l * (n / 12) ≤ M) :
    finalRampCount 13 l M n + (if l = 2 then 4 else 5) ≤ intervalMaximumSize M n := by
  obtain ⟨v, rfl⟩ := (show 12 ∣ n by omega)
  rw [show 12 * v / 12 = v by omega] at hM
  obtain ⟨A, hA, ha, hcard⟩ := fourth_local_thirteen_witness h13 (by omega) hl hM
  rw [← hcard]
  exact le_intervalMaximumSize hA ha

end Erdos361.Reciprocal
