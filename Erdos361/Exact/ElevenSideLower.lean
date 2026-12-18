module

public import Erdos361.Exact.FinalSwitchFloors
import Erdos361.Exact.ElevenRampEdge
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Choose

/-!
# Witnesses on the two sides of three tenths

Start with the strict progressions in labels zero through l. At the
short cutoffs add three sites in label one and, for l = 2, one in
label two. At the long cutoffs add one in each of labels 1, 2, 5, 6.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A representation has total label at least ten. A surcharge of
d per label rules one out if the exceptions cost less than 10d. -/
private theorem eleven_side_avoids {v d : ℕ} {A : Finset ℕ} (h11 : ¬ 11 ∣ 10 * v)
    (f : ℕ → ℕ) (hA : ∀ x ∈ A, ∃ j : ℕ, 11 ∣ x + j * (10 * v) ∧ j * (v + d) ≤ x + f x)
    (hf : ∀ B : Finset ℕ, ∑ x ∈ B, x = 10 * v → ∑ x ∈ B, f x < 10 * d) :
    Avoids A (10 * v) := by
  intro B hB hsum
  choose! j hj hle using fun x (hx : x ∈ B) => hA x (Finset.mem_powerset.mp hB hx)
  have hd : 11 ∣ ∑ x ∈ B, (x + j x * (10 * v)) := Finset.dvd_sum hj
  rw [Finset.sum_add_distrib, hsum, ← Finset.sum_mul, Nat.add_comm, ← Nat.succ_mul] at hd
  have := ((by decide : Nat.Prime 11).dvd_mul.mp hd).resolve_right h11
  have hmin := Nat.mul_le_mul_right (v + d) (show 10 ≤ ∑ x ∈ B, j x by omega)
  have h := Finset.sum_le_sum hle
  rw [← Finset.sum_mul, Finset.sum_add_distrib, hsum] at h
  have := hf B hsum
  omega

/-- The exceptions to ten units per label cost at most 92 or 99. -/
private theorem eleven_side_short {v l : ℕ} {A : Finset ℕ} (h11 : ¬ 11 ∣ 10 * v)
    (hv : 100 ≤ v) (hl : l = 2 ∨ l = 3)
    (hA : ∀ x ∈ A, x = v - 22 ∨ x = v - 11 ∨ x = v ∨ (l = 2 ∧ x = 2 * v) ∨
      ∃ j ≤ l, j * v + 11 ≤ x ∧ x ≡ j * v [MOD 11]) :
    Avoids A (10 * v) := by
  let f (x : ℕ) := (if x = v - 22 then 32 else 0) + (if x = v - 11 then 21 else 0) +
    (if x = v then 10 else 0) + (if x = 2 * v + 11 then 9 else 0) +
    (if l = 2 then (if x = 2 * v then 20 else 0)
      else (if x = 3 * v + 11 then 19 else 0) + (if x = 3 * v + 22 then 8 else 0))
  apply eleven_side_avoids (d := 10) h11 f
  · intro x hx
    rcases hA x hx with rfl | rfl | rfl | ⟨rfl, rfl⟩ | ⟨j, hj, hx, hm⟩
    · exact ⟨1, by omega, by simp only [f, ↓reduceIte]; omega⟩
    · exact ⟨1, by omega, by simp only [f, ↓reduceIte]; omega⟩
    · exact ⟨1, by omega, by simp only [f, ↓reduceIte]; omega⟩
    · exact ⟨2, by omega, by simp only [f, ↓reduceIte]; omega⟩
    refine ⟨j, ?_, ?_⟩
    · rw [Nat.mul_left_comm j]
      unfold Nat.ModEq at hm
      omega
    · unfold Nat.ModEq at hm
      rcases (show j ≤ 1 ∨ j = 2 ∨ j = 3 by omega) with h | rfl | rfl
      · rw [Nat.mul_add]
        omega
      · by_cases h : x = 2 * v + 11
        · simp only [f, h, ↓reduceIte]
          omega
        · omega
      · have h : l ≠ 2 := by omega
        by_cases h₁ : x = 3 * v + 11
        · simp only [f, h, h₁, ↓reduceIte]
          omega
        by_cases h₂ : x = 3 * v + 22
        · simp only [f, h, h₂, ↓reduceIte]
          omega
        omega
  · intro B _
    have h (x k : ℕ) : (if x ∈ B then k else 0) ≤ k := by split <;> omega
    have ha := h (v - 22) 32
    have hb := h (v - 11) 21
    have hc := h v 10
    have hd := h (2 * v + 11) 9
    rcases hl with rfl | rfl
    · simp only [f, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_ite_eq']
      have := h (2 * v) 20
      omega
    · simp only [f, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, Finset.sum_add_distrib,
        Finset.sum_ite_eq']
      have := h (3 * v + 11) 19
      have := h (3 * v + 22) 8
      omega

/-- The two largest added sites already exceed the target together,
so the exceptions in a representation cost at most nine. -/
private theorem eleven_side_long {v : ℕ} {A : Finset ℕ} (h11 : ¬ 11 ∣ 10 * v)
    (hv : 100 ≤ v) (hA : ∀ x ∈ A, x = v ∨ x = 2 * v ∨ x = 5 * v ∨ x = 6 * v ∨
      ∃ j ≤ 7, j * v + 11 ≤ x ∧ x ≡ j * v [MOD 11]) :
    Avoids A (10 * v) := by
  let f (x : ℕ) := (if x = v then 1 else 0) + (if x = 2 * v then 2 else 0) +
    (if x = 5 * v then 5 else 0) + (if x = 6 * v then 6 else 0)
  apply eleven_side_avoids (d := 1) h11 f
  · intro x hx
    rcases hA x hx with rfl | rfl | rfl | rfl | ⟨j, hj, hx, hm⟩
    · exact ⟨1, by omega, by simp only [f, ↓reduceIte]; omega⟩
    · exact ⟨2, by omega, by simp only [f, ↓reduceIte]; omega⟩
    · exact ⟨5, by omega, by simp only [f, ↓reduceIte]; omega⟩
    · exact ⟨6, by omega, by simp only [f, ↓reduceIte]; omega⟩
    refine ⟨j, ?_, ?_⟩
    · rw [Nat.mul_left_comm j]
      unfold Nat.ModEq at hm
      omega
    · rw [Nat.mul_add, Nat.mul_one]
      omega
  · intro B hsum
    have h56 : ¬ (5 * v ∈ B ∧ 6 * v ∈ B) := by
      rintro ⟨h5, h6⟩
      have hsub : ({5 * v, 6 * v} : Finset ℕ) ⊆ B := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h := Finset.sum_le_sum_of_subset (f := fun x => x) hsub
      rw [Finset.sum_insert (by simp; omega), Finset.sum_singleton, hsum] at h
      omega
    simp only [f, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rcases not_and_or.mp h56 with h | h <;> rw [ite_eq_right h] <;> split_ifs <;> omega

/-- The four vectors are (3,1), (3,0,0), (1,1,0,0,1,1) and
(1,1,0,0,1,1,0), in order of increasing last label. -/
theorem eleven_side_witness {v M l : ℕ} (h11 : ¬ 11 ∣ 10 * v)
    (hv : 100 ≤ v) (hl : l = 2 ∨ l = 3 ∨ l = 6 ∨ l = 7) (hM : l * v ≤ M) :
    ∃ A ⊆ Finset.Icc 1 M, Avoids A (10 * v) ∧
      A.card = finalRampCount 11 l M (10 * v) + (if l = 3 then 3 else 4) := by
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
  have hnot {j x : ℕ} (hj : j ≤ 7) (hx : x ≤ j * v) (hm : x ≡ j * v [MOD 11]) :
      x ∉ A := by
    intro hxA
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hxA
    have := Finset.mem_range.mp hi
    obtain ⟨hlo, _, hi⟩ := hc hxi
    have hij := eleven_unique h11 (by omega) (by omega) (hi.symm.trans hm)
    subst i
    omega
  have h1 : v ∉ A := hnot (by decide : 1 ≤ 7) (by omega) (by rw [one_mul])
  have h2 : 2 * v ∉ A := hnot (by decide : 2 ≤ 7) le_rfl (Nat.ModEq.refl _)
  have hsub : A ⊆ Finset.Icc 1 M := by
    intro x hx
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hlo, hhi, _⟩ := hc hj
    exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
  have hsite (x : ℕ) (hx : x ∈ A) : ∃ j ≤ l, j * v + 11 ≤ x ∧ x ≡ j * v [MOD 11] := by
    obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.mp hx
    exact ⟨j, Nat.le_of_lt_succ (Finset.mem_range.mp hj), (hc hx).1, (hc hx).2.2⟩
  have hM₂ : 2 * v ≤ M := (Nat.mul_le_mul_right v (show 2 ≤ l by omega)).trans hM
  by_cases hs : l = 2 ∨ l = 3
  · have ha : v - 22 ∉ A := hnot (by decide : 1 ≤ 7) (by omega) (by unfold Nat.ModEq; omega)
    have hb : v - 11 ∉ A := hnot (by decide : 1 ≤ 7) (by omega) (by unfold Nat.ModEq; omega)
    let T := if l = 2 then insert (2 * v) A else A
    let B := insert (v - 22) (insert (v - 11) (insert v T))
    have hB (x : ℕ) (hx : x ∈ B) :
        x = v - 22 ∨ x = v - 11 ∨ x = v ∨ (l = 2 ∧ x = 2 * v) ∨ x ∈ A := by
      by_cases h : l = 2 <;> simpa [B, T, h] using hx
    refine ⟨B, ?_, eleven_side_short h11 hv hs ?_, ?_⟩
    · intro x hx
      rcases hB x hx with h | h | h | h | h <;>
        first | exact hsub h | exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro x hx
      exact (hB x hx).imp_right fun h => h.imp_right fun h =>
        h.imp_right fun h => h.imp_right (hsite x)
    · unfold B T
      rcases hs with rfl | rfl <;>
        simp [Finset.card_insert_of_notMem, ha, hb, h1, h2, hcard,
          show v - 22 ≠ v - 11 by omega, show v - 22 ≠ v by omega,
          show v - 22 ≠ 2 * v by omega, show v - 11 ≠ v by omega,
          show v - 11 ≠ 2 * v by omega, show v ≠ 2 * v by omega]
  · have hM₆ : 6 * v ≤ M := (Nat.mul_le_mul_right v (show 6 ≤ l by omega)).trans hM
    have h5 : 5 * v ∉ A := hnot (by decide : 5 ≤ 7) le_rfl (Nat.ModEq.refl _)
    have h6 : 6 * v ∉ A := hnot (by decide : 6 ≤ 7) le_rfl (Nat.ModEq.refl _)
    let B := insert v (insert (2 * v) (insert (5 * v) (insert (6 * v) A)))
    refine ⟨B, ?_, eleven_side_long h11 hv ?_, ?_⟩
    · intro x hx
      simp only [B, Finset.mem_insert] at hx
      rcases hx with h | h | h | h | h <;>
        first | exact hsub h | exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro x hx
      simp only [B, Finset.mem_insert] at hx
      refine hx.imp_right fun h => h.imp_right fun h => h.imp_right fun h => h.imp_right ?_
      intro h
      obtain ⟨j, hj, hxj⟩ := hsite x h
      exact ⟨j, by omega, hxj⟩
    · simp [B, Finset.card_insert_of_notMem, h1, h2, h5, h6, hcard, show l ≠ 3 by omega,
        show v ≠ 2 * v by omega, show v ≠ 5 * v by omega, show v ≠ 6 * v by omega,
        show 2 * v ≠ 5 * v by omega, show 2 * v ≠ 6 * v by omega, show 5 * v ≠ 6 * v by omega]

/-- The modular ramp achieves the stated count at all four cutoffs. -/
theorem eleven_side_lower {n M l : ℕ} (hd : 420 ∣ n) (h11 : ¬ 11 ∣ n)
    (hn : 1000 ≤ n) (hl : l = 2 ∨ l = 3 ∨ l = 6 ∨ l = 7) (hM : l * (n / 10) ≤ M) :
    finalRampCount 11 l M n + (if l = 3 then 3 else 4) ≤ intervalMaximumSize M n := by
  obtain ⟨v, rfl⟩ := (show 10 ∣ n by omega)
  rw [show 10 * v / 10 = v by omega] at hM
  obtain ⟨A, hA, ha, hcard⟩ := eleven_side_witness h11 (by omega) hl hM
  rw [← hcard]
  exact le_intervalMaximumSize hA ha

end Erdos361.Reciprocal
