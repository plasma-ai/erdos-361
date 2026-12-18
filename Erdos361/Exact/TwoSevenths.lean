module

public import Erdos361.Reciprocal.Definitions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr

/-!
# Two bands at 2/7 and their reflection at 5/7

Write n = 7V = 8U + 4p with p = 0 or 1. At the lower cutoff the
two intervals have a few exceptional endpoints. At the reflected
cutoff the construction consists of five intervals, including the
midpoint in the fourth.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private def twoSeventhsBands (U V p : ℕ) : Finset ℕ :=
  Finset.Icc (U - 1) (V + 1) ∪ Finset.Icc (2 * U + p) (2 * V)

private def twoSeventhsLabel (U p x : ℕ) : ℕ :=
  if x < 2 * U + p then 1 else 2

/-- Compare the lower endpoints with the label times U + 1/2 + p.
Distinctness bounds the total shortfall by (6 + 9p)/2. -/
private theorem two_sevenths_label_le {U V p : ℕ} {B : Finset ℕ}
    (hn : 7 * V = 8 * U + 4 * p) (hp : p ≤ 1)
    (hB : B ⊆ twoSeventhsBands U V p) (hs : ∑ x ∈ B, x = 7 * V) :
    ∑ x ∈ B, twoSeventhsLabel U p x ≤ 7 := by
  have hterm (x : ℕ) (hx : x ∈ B) :
      twoSeventhsLabel U p x * (2 * U + 1 + 2 * p) ≤ 2 * x +
        (if x = U - 1 then 3 + 2 * p else 0) + (if x = U then 1 + 2 * p else 0) +
        (if x = U + 1 then p else 0) + (if x = 2 * U + p then 2 + 2 * p else 0) +
        (if x = 2 * U + p + 1 then 2 * p else 0) := by
    have h := hB hx
    simp only [twoSeventhsBands, Finset.mem_union, Finset.mem_Icc] at h
    unfold twoSeventhsLabel
    grind (splits := 16) only
  have h := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum B (fun x => x) 2,
    Finset.sum_ite_eq', hs] at h
  have h' : (∑ x ∈ B, twoSeventhsLabel U p x) * (2 * U + 1 + 2 * p) ≤
      2 * (7 * V) + (3 + 2 * p) + (1 + 2 * p) + p + (2 + 2 * p) + 2 * p := by
    apply h.trans
    gcongr <;> split <;> omega
  by_contra! hh
  have := Nat.mul_le_mul_right (2 * U + 1 + 2 * p) hh
  omega

/-- Compare the upper endpoints with the label times V - 1.
Only four sites can contribute an excess, totalling at most six. -/
private theorem two_sevenths_avoids {U V p : ℕ} (hn : 7 * V = 8 * U + 4 * p)
    (hp : p ≤ 1) (hU : 4 ≤ U) : Avoids (twoSeventhsBands U V p) (7 * V) := by
  intro B hB hs
  have hsub := Finset.mem_powerset.mp hB
  have hterm (x : ℕ) (hx : x ∈ B) :
      x ≤ twoSeventhsLabel U p x * (V - 1) +
        (if x = V + 1 then 2 else 0) + (if x = V then 1 else 0) +
        (if x = 2 * V then 2 else 0) + (if x = 2 * V - 1 then 1 else 0) := by
    have h := hsub hx
    simp only [twoSeventhsBands, Finset.mem_union, Finset.mem_Icc] at h
    unfold twoSeventhsLabel
    grind (splits := 16) only
  have h := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq', hs] at h
  have h' : 7 * V ≤ 7 * (V - 1) + 2 + 1 + 2 + 1 := by
    apply h.trans
    gcongr
    · exact two_sevenths_label_le hn hp hsub hs
    all_goals split <;> omega
  omega

private def twoSeventhsHighBands (U V p : ℕ) : Finset ℕ :=
  Finset.Icc (U + p) V ∪ Finset.Icc (2 * U + 1) (2 * V) ∪
    Finset.Icc (3 * U + 1 + p) (3 * V) ∪ Finset.Icc (4 * U + 2 * p) (4 * V - 1) ∪
    Finset.Icc (5 * U + 3 * p) (5 * V - 1)

/-- A term in band j lies between jn/8 and jn/7. Record the sites
at which either bound could be attained. -/
private theorem two_sevenths_high_label {U V p x : ℕ} (hn : 7 * V = 8 * U + 4 * p)
    (hp : p ≤ 1) (hU : 4 ≤ U) (hx : x ∈ twoSeventhsHighBands U V p) :
    ∃ j : ℕ, j * (7 * V) ≤ 8 * x ∧ x ≤ j * V ∧
      (j * (7 * V) = 8 * x →
        x = U + p ∨ x = 2 * U + 1 ∨ x = 4 * U + 2 * p ∨ x = 5 * U + 3 * p) ∧
      (x = j * V → x = V ∨ x = 2 * V ∨ x = 3 * V) := by
  simp only [twoSeventhsHighBands, Finset.mem_union, Finset.mem_Icc] at hx
  rcases hx with (((h | h) | h) | h) | h
  · exact ⟨1, by omega⟩
  · exact ⟨2, by omega⟩
  · exact ⟨3, by omega⟩
  · exact ⟨4, by omega⟩
  · exact ⟨5, by omega⟩

private theorem two_sevenths_lower_endpoints {U V p : ℕ} {B : Finset ℕ}
    (hn : 7 * V = 8 * U + 4 * p) (hp : p ≤ 1) (hU : 4 ≤ U)
    (hB : ∀ x ∈ B, x = U + p ∨ x = 2 * U + 1 ∨ x = 4 * U + 2 * p ∨ x = 5 * U + 3 * p)
    (hs : ∑ x ∈ B, x = 7 * V) : False := by
  have hterm (x : ℕ) (hx : x ∈ B) :
      x = (if x = U + p then U + p else 0) + (if x = 2 * U + 1 then 2 * U + 1 else 0) +
        (if x = 4 * U + 2 * p then 4 * U + 2 * p else 0) +
        (if x = 5 * U + 3 * p then 5 * U + 3 * p else 0) := by
    have := hB x hx
    grind only
  have h := Finset.sum_congr rfl hterm
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hs] at h
  split_ifs at h <;> omega

private theorem two_sevenths_upper_endpoints {V : ℕ} {B : Finset ℕ} (hV : 0 < V)
    (hB : ∀ x ∈ B, x = V ∨ x = 2 * V ∨ x = 3 * V)
    (hs : ∑ x ∈ B, x = 7 * V) : False := by
  have hterm (x : ℕ) (hx : x ∈ B) :
      x = (if x = V then V else 0) + (if x = 2 * V then 2 * V else 0) +
        (if x = 3 * V then 3 * V else 0) := by
    have := hB x hx
    grind only
  have h := Finset.sum_congr rfl hterm
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hs] at h
  split_ifs at h <;> omega

/-- A label sum at most seven forces every term to be an upper endpoint.
A label sum at least eight forces every term to be a lower endpoint. -/
private theorem two_sevenths_high_avoids {U V p : ℕ} (hn : 7 * V = 8 * U + 4 * p)
    (hp : p ≤ 1) (hU : 4 ≤ U) : Avoids (twoSeventhsHighBands U V p) (7 * V) := by
  intro B hB hs
  choose! j hj using fun x (hx : x ∈ B) =>
    two_sevenths_high_label hn hp hU (Finset.mem_powerset.mp hB hx)
  by_cases h : ∑ x ∈ B, j x ≤ 7
  · apply two_sevenths_upper_endpoints (by omega) _ hs
    intro x hx
    apply (hj x hx).2.2.2
    by_contra hne
    have hlt := Finset.sum_lt_sum (fun y hy => (hj y hy).2.1)
      ⟨x, hx, lt_of_le_of_ne (hj x hx).2.1 hne⟩
    rw [hs, ← Finset.sum_mul] at hlt
    have := Nat.mul_le_mul_right V h
    omega
  apply two_sevenths_lower_endpoints hn hp hU _ hs
  intro x hx
  apply (hj x hx).2.2.1
  by_contra hne
  have hlt := Finset.sum_lt_sum (fun y hy => (hj y hy).1)
    ⟨x, hx, lt_of_le_of_ne (hj x hx).1 hne⟩
  rw [← Finset.sum_mul, ← Finset.mul_sum B (fun x => x) 8, hs] at hlt
  have := Nat.mul_le_mul_right (7 * V) (lt_of_not_ge h)
  omega

/-- Append a disjoint interval above the current endpoint. -/
private theorem two_sevenths_append {B : Finset ℕ} {a b c : ℕ} (hB : B ⊆ Finset.Icc 1 a)
    (hab : a < b) (hbc : b ≤ c) :
    B ∪ Finset.Icc b c ⊆ Finset.Icc 1 c ∧ (B ∪ Finset.Icc b c).card = B.card + (c + 1 - b) := by
  constructor
  · intro x hx
    apply Finset.mem_Icc.mpr
    rcases Finset.mem_union.mp hx with h | h
    · have := Finset.mem_Icc.mp (hB h)
      omega
    · have := Finset.mem_Icc.mp h
      omega
  · have hd : Disjoint B (Finset.Icc b c) :=
      Finset.disjoint_left.mpr fun _ hx hy =>
        (hab.trans_le (Finset.mem_Icc.mp hy).1).not_ge (Finset.mem_Icc.mp (hB hx)).2
    rw [Finset.card_union_of_disjoint hd, Nat.card_Icc]

/-- The first two bands attain the lower bound once the cutoff reaches 2n/7. -/
theorem two_sevenths_lower_near {U V p M : ℕ} (hn : 7 * V = 8 * U + 4 * p)
    (hp : p ≤ 1) (hU : 4 ≤ U) (hM : 2 * V ≤ M) :
    3 * (V - U) - p + 4 ≤ intervalMaximumSize M (7 * V) := by
  have h₁ : Finset.Icc (U - 1) (V + 1) ⊆ Finset.Icc 1 (V + 1) := by
    intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  obtain ⟨h₂, hc₂⟩ := two_sevenths_append h₁ (b := 2 * U + p) (c := 2 * V) (by omega) (by omega)
  have h := le_intervalMaximumSize (h₂.trans (Finset.Icc_subset_Icc_right hM))
    (two_sevenths_avoids hn hp hU)
  rw [hc₂, Nat.card_Icc] at h
  omega

/-- The five reflected bands end one site before 5n/7. -/
theorem two_sevenths_high_lower_near {U V p M : ℕ} (hn : 7 * V = 8 * U + 4 * p)
    (hp : p ≤ 1) (hU : 4 ≤ U) (hM : 5 * V - 1 ≤ M) :
    U + V + p + 1 ≤ intervalMaximumSize M (7 * V) := by
  have h₁ : Finset.Icc (U + p) V ⊆ Finset.Icc 1 V := by
    intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  obtain ⟨h₂, hc₂⟩ := two_sevenths_append h₁ (b := 2 * U + 1) (c := 2 * V) (by omega) (by omega)
  obtain ⟨h₃, hc₃⟩ := two_sevenths_append h₂ (b := 3 * U + 1 + p) (c := 3 * V)
    (by omega) (by omega)
  obtain ⟨h₄, hc₄⟩ := two_sevenths_append h₃ (b := 4 * U + 2 * p) (c := 4 * V - 1)
    (by omega) (by omega)
  obtain ⟨h₅, hc₅⟩ := two_sevenths_append h₄ (b := 5 * U + 3 * p) (c := 5 * V - 1)
    (by omega) (by omega)
  have h := le_intervalMaximumSize (h₅.trans (Finset.Icc_subset_Icc_right hM))
    (two_sevenths_high_avoids hn hp hU)
  rw [hc₅, hc₄, hc₃, hc₂, Nat.card_Icc] at h
  omega

/-- At 2/7 the two bands give the ceiling of 3n/56 plus four. -/
theorem two_sevenths_lower {n : ℕ} (hd : 420 ∣ n) (hn : 0 < n) :
    (3 * n + 55) / 56 + 4 ≤ intervalMaximumSize (2 * n / 7) n := by
  obtain ⟨w, rfl⟩ := hd
  have h := two_sevenths_lower_near (U := 420 * w / 8) (V := 60 * w) (p := w % 2)
    (by omega) (by omega) (by omega) le_rfl
  rw [show 2 * (420 * w) / 7 = 2 * (60 * w) by omega,
    show 420 * w = 7 * (60 * w) by omega]
  have hp : w % 2 = 0 ∨ w % 2 = 1 := by omega
  rcases hp with hp | hp <;> omega

/-- At 5/7 the reflected prefix ends at 2n/7 - 1. -/
theorem two_sevenths_high_lower {n : ℕ} (hd : 420 ∣ n) (hn : 0 < n) :
    n / 2 - (2 * n / 7 - 1) + (3 * n + 55) / 56 ≤ intervalMaximumSize (5 * n / 7) n := by
  obtain ⟨w, rfl⟩ := hd
  have h := two_sevenths_high_lower_near (U := 420 * w / 8) (V := 60 * w) (p := w % 2)
    (M := 5 * (60 * w)) (by omega) (by omega) (by omega) (by omega)
  rw [show 5 * (420 * w) / 7 = 5 * (60 * w) by omega,
    show 420 * w = 7 * (60 * w) by omega]
  have hp : w % 2 = 0 ∨ w % 2 = 1 := by omega
  rcases hp with hp | hp <;> omega

end Erdos361.Reciprocal
