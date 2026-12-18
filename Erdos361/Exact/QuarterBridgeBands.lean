module

public import Erdos361.Reciprocal.Definitions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr

/-!
# Three bands above 3/7

Write n = 7V = 4b - 2. The second band starts at b. In the
reflected construction include the midpoint 2b - 1 and raise
the first or third lower endpoint to compensate.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private def quarterBridgeBands (a b c V M : ℕ) : Finset ℕ :=
  Finset.Icc a V ∪ Finset.Icc b (2 * V) ∪ Finset.Icc c (3 * V) ∪ Finset.Icc (2 * b - 1) M

/-- Compare four times each term to its label times 2b and 4V - 1.
Only the endpoints of the bands can violate these bounds. -/
private theorem quarter_bridge_bands_label {a b c V M d₁ d₃ d₄ x : ℕ}
    (hb : 1 ≤ b) (hM : M < 4 * V) (h₁ : 2 * b ≤ 4 * a + d₁) (h₁' : d₁ ≤ 4)
    (h₃ : 3 * (2 * b) ≤ 4 * c + d₃) (h₃' : d₃ ≤ 4)
    (h₄ : M < (2 * b - 1) ∨ d₄ = 4) (hx : x ∈ quarterBridgeBands a b c V M) :
    ∃ j : ℕ, j * (2 * b) ≤ 4 * x +
        (if x = a then d₁ else 0) +
        (if x = c then d₃ else 0) + (if x = (2 * b - 1) then d₄ else 0) ∧
      4 * x ≤ j * (4 * V - 1) + (if x = V then 1 else 0) +
        (if x = 2 * V then 2 else 0) + (if x = 3 * V then 3 else 0) := by
  simp only [quarterBridgeBands, Finset.mem_union, Finset.mem_Icc] at hx
  rcases hx with ((h | h) | h) | h
  · have hlo : 1 * (2 * b) ≤ 4 * x + (if x = a then d₁ else 0) := by
      split <;> omega
    have hhi : 4 * x ≤ 1 * (4 * V - 1) + (if x = V then 1 else 0) := by
      split <;> omega
    exact ⟨1, by omega⟩
  · have hlo : 2 * (2 * b) ≤ 4 * x := by omega
    have hhi : 4 * x ≤ 2 * (4 * V - 1) + (if x = 2 * V then 2 else 0) := by
      split <;> omega
    exact ⟨2, by omega⟩
  · have hlo : 3 * (2 * b) ≤ 4 * x + (if x = c then d₃ else 0) := by
      split <;> omega
    have hhi : 4 * x ≤ 3 * (4 * V - 1) + (if x = 3 * V then 3 else 0) := by
      split <;> omega
    exact ⟨3, by omega⟩
  · have hlo : 4 * (2 * b) ≤ 4 * x + (if x = (2 * b - 1) then d₄ else 0) := by
      split <;> omega
    exact ⟨4, by omega⟩

/-- The total lower shortfall is at most seven and the upper excess
at most six. A sum of n would require a label sum below eight and
above seven. -/
private theorem quarter_bridge_bands_avoids {a b c V M d₁ d₃ d₄ : ℕ}
    (hn : 7 * V + 2 = 4 * b) (hb : 1 ≤ b) (hM : M < 4 * V) (h₁ : 2 * b ≤ 4 * a + d₁) (h₁' : d₁ ≤ 4)
    (h₃ : 3 * (2 * b) ≤ 4 * c + d₃) (h₃' : d₃ ≤ 4)
    (h₄ : M < (2 * b - 1) ∨ d₄ = 4) (hd : d₁ + d₃ + d₄ ≤ 7) :
    Avoids (quarterBridgeBands a b c V M) (7 * V) := by
  intro B hB hs
  choose! j hj using fun x (hx : x ∈ B) =>
    quarter_bridge_bands_label hb hM h₁ h₁' h₃ h₃' h₄ (Finset.mem_powerset.mp hB hx)
  have h₇ : ∑ x ∈ B, j x ≤ 7 := by
    have h := Finset.sum_le_sum (fun x hx => (hj x hx).1)
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum B (fun x => x) 4,
      Finset.sum_ite_eq', hs] at h
    have h' : (∑ x ∈ B, j x) * (2 * b) ≤ 4 * (7 * V) + d₁ + d₃ + d₄ := by
      apply h.trans
      gcongr <;> split <;> omega
    by_contra! hh
    have := Nat.mul_le_mul_right (2 * b) hh
    omega
  have h := Finset.sum_le_sum (fun x hx => (hj x hx).2)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum B (fun x => x) 4,
    Finset.sum_ite_eq', hs] at h
  have h' : 4 * (7 * V) ≤ 7 * (4 * V - 1) + 1 + 2 + 3 := by
    apply h.trans
    gcongr <;> split <;> omega
  omega

/-- Count the three bands and the possibly empty interval above them. -/
private theorem quarter_bridge_bands_count {a b c V M N : ℕ}
    (ha : 0 < a) (hb : V < b) (hc : 2 * V < c) (hh : 3 * V < (2 * b - 1))
    (hM : 3 * V ≤ M) (hN : M ≤ N) (hA : Avoids (quarterBridgeBands a b c V M) (7 * V)) :
    (V + 1 - a) + (2 * V + 1 - b) + (3 * V + 1 - c) + (M + 1 - (2 * b - 1)) ≤
      intervalMaximumSize N (7 * V) := by
  have hsub : quarterBridgeBands a b c V M ⊆ Finset.Icc 1 N := by
    intro x hx
    simp only [quarterBridgeBands, Finset.mem_union, Finset.mem_Icc] at hx ⊢
    omega
  have h₂ : Disjoint (Finset.Icc a V) (Finset.Icc b (2 * V)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [Finset.mem_Icc] at hx hy
    omega
  have h₃ : Disjoint (Finset.Icc a V ∪ Finset.Icc b (2 * V)) (Finset.Icc c (3 * V)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [Finset.mem_union, Finset.mem_Icc] at hx hy
    omega
  have h₄ : Disjoint (Finset.Icc a V ∪ Finset.Icc b (2 * V) ∪ Finset.Icc c (3 * V))
      (Finset.Icc (2 * b - 1) M) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [Finset.mem_union, Finset.mem_Icc] at hx hy
    omega
  have h := le_intervalMaximumSize hsub hA
  rw [quarterBridgeBands, Finset.card_union_of_disjoint h₄, Finset.card_union_of_disjoint h₃,
    Finset.card_union_of_disjoint h₂] at h
  simpa only [Nat.card_Icc] using h

set_option maxHeartbeats 800000 in
/-- Witnesses for the two cutoffs. The residue modulo eight determines
which lower endpoints need the extra site. -/
theorem quarter_bridge_witnesses {n : ℕ} (hd : 210 ∣ n) (h4 : ¬ 4 ∣ n) (hn : 1000 ≤ n) :
    3 * n / 28 + 3 ≤ intervalMaximumSize (3 * n / 7) n ∧
    n / 2 - 3 * n / 7 + 3 * n / 28 + 2 ≤ intervalMaximumSize (4 * n / 7) n := by
  let V := n / 7
  let U := n / 8
  let b := n / 4 + 1
  have hV : 7 * V = n := by unfold V; omega
  have hb : 7 * V + 2 = 4 * b := by unfold b; omega
  have h2 := (by decide : 2 ∣ 210).trans hd
  clear hd
  have hr : n = 8 * U + 2 ∨ n = 8 * U + 6 := by unfold U; omega
  clear h2 h4
  rcases hr with h | h
  · constructor
    · have ha : Avoids (quarterBridgeBands U b (3 * U + 1) V (3 * n / 7)) (7 * V) := by
        apply quarter_bridge_bands_avoids (d₁ := 2) (d₃ := 2) (d₄ := 0) hb <;> omega
      have hw := quarter_bridge_bands_count (by omega) (by omega) (by omega) (by omega)
        (by omega) le_rfl ha
      rw [hV] at hw
      omega
    · have ha : Avoids (quarterBridgeBands (U + 1) b (3 * U + 1) V (4 * n / 7 - 1)) (7 * V) := by
        apply quarter_bridge_bands_avoids (d₁ := 0) (d₃ := 2) (d₄ := 4) hb <;> omega
      have hw := quarter_bridge_bands_count (by omega) (by omega) (by omega) (by omega)
        (by omega) (Nat.sub_le (4 * n / 7) 1) ha
      rw [hV] at hw
      omega
  · constructor
    · have ha : Avoids (quarterBridgeBands (U + 1) b (3 * U + 2) V (3 * n / 7)) (7 * V) := by
        apply quarter_bridge_bands_avoids (d₁ := 0) (d₃ := 4) (d₄ := 0) hb <;> omega
      have hw := quarter_bridge_bands_count (by omega) (by omega) (by omega) (by omega)
        (by omega) le_rfl ha
      rw [hV] at hw
      omega
    · have ha : Avoids (quarterBridgeBands (U + 1) b (3 * U + 3) V (4 * n / 7 - 1)) (7 * V) := by
        apply quarter_bridge_bands_avoids (d₁ := 0) (d₃ := 0) (d₄ := 4) hb <;> omega
      have hw := quarter_bridge_bands_count (by omega) (by omega) (by omega) (by omega)
        (by omega) (Nat.sub_le (4 * n / 7) 1) ha
      rw [hV] at hw
      omega

end Erdos361.Reciprocal
