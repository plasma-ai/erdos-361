module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # Counting compatible pairs in CRT fibers

Group the projected labels by their common residue modulo the gcd. If one side has
`q * b + r` labels in fibers of capacity `b`, their total excess above height `r`
is at most `q * (b - r)`. This gives the sharp compatible-pair bound without
sorting either family of fibers. -/

@[expose] public section

namespace Erdos361

/-- With total at most `q * b + r`, the fiber sizes above level `r` have at most
`q * (b-r)` excess in total. -/
theorem sum_fiber_excess_le {ι : Type*} (I : Finset ι) (A : ι → ℕ) {b q r : ℕ}
    (hr : r ≤ b) (hA : ∀ i ∈ I, A i ≤ b) (ht : ∑ i ∈ I, A i ≤ q * b + r) :
    ∑ i ∈ I, (A i - r) ≤ q * (b - r) := by
  classical
  let T := I.filter fun i => r < A i
  have hTI : T ⊆ I := Finset.filter_subset _ _
  have hsum : ∑ i ∈ T, (A i - r) = ∑ i ∈ I, (A i - r) := by
    apply Finset.sum_subset hTI
    intro i hi hnot
    have hle : A i ≤ r := by
      by_contra hg
      exact hnot (Finset.mem_filter.mpr ⟨hi, by omega⟩)
    omega
  rw [← hsum]
  by_cases hn : T.card ≤ q
  · calc
      _ ≤ ∑ _i ∈ T, (b - r) := Finset.sum_le_sum fun i hi => Nat.sub_le_sub_right (hA i (hTI hi)) r
      _ ≤ q * (b - r) := by simpa using Nat.mul_le_mul_right (b - r) hn
  · have hcount : (∑ i ∈ T, (A i - r)) + T.card * r = ∑ i ∈ T, A i := by
      rw [← Nat.nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (Finset.mem_filter.mp hi).2.le
    have htotal := (Finset.sum_le_sum_of_subset_of_nonneg hTI (fun _ _ _ => Nat.zero_le _)).trans ht
    have hmr := Nat.mul_le_mul_right r (show q + 1 ≤ T.card by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmr
    have hsplit : q * (b - r) + q * r = q * b := by rw [← Nat.mul_add, Nat.sub_add_cancel hr]
    omega

/-- The sharp upper on compatible pairs of labels for two projection moduli.
`b₀,b` are their fiber capacities over the gcd, and `j₀,j` bound the numbers of labels. -/
def crtPairCap (b₀ b j₀ j : ℕ) : ℕ :=
  let q₀ := j₀ / b₀
  let q := j / b
  if q₀ < q then j₀ * b
  else if q < q₀ then b₀ * j
  else q₀ * b₀ * b + (j₀ % b₀) * (j % b)

/-- Bound the number of compatible pairs by the CRT cap of the two total ranks.
Each common residue class contributes a product of its two fiber sizes. -/
theorem sum_mul_le_crtPairCap {ι : Type*} (I : Finset ι) (A B : ι → ℕ) {b₀ b j₀ j : ℕ}
    (hb₀ : 0 < b₀) (hA : ∀ i ∈ I, A i ≤ b₀) (hB : ∀ i ∈ I, B i ≤ b)
    (htA : ∑ i ∈ I, A i ≤ j₀) (htB : ∑ i ∈ I, B i ≤ j) :
    ∑ i ∈ I, A i * B i ≤ crtPairCap b₀ b j₀ j := by
  unfold crtPairCap
  dsimp only
  split
  · calc
      _ ≤ ∑ i ∈ I, A i * b := Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (hB i hi)
      _ ≤ j₀ * b := by rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ htA
  split
  · calc
      _ ≤ ∑ i ∈ I, b₀ * B i := Finset.sum_le_sum fun i hi => Nat.mul_le_mul_right _ (hA i hi)
      _ ≤ b₀ * j := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ htB
  rename_i hn
  let r := j₀ % b₀
  let q := j₀ / b₀
  let t := j % b
  have hq : j / b = q := by dsimp [q]; omega
  have hr : r ≤ b₀ := (Nat.mod_lt _ hb₀).le
  have h₀ : q * b₀ + r = j₀ := Nat.div_add_mod' _ _
  have h₁ : q * b + t = j := by rw [← hq]; exact Nat.div_add_mod' _ _
  have hrest := sum_fiber_excess_le I A hr hA (htA.trans h₀.ge)
  have hpoint (i : ι) (hi : i ∈ I) : A i * B i ≤ r * B i + (A i - r) * b := by
    have hs := Nat.mul_le_mul_right (B i) (show A i ≤ r + (A i - r) by omega)
    rw [Nat.add_mul] at hs
    exact hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hB i hi)) _)
  calc
    _ ≤ ∑ i ∈ I, (r * B i + (A i - r) * b) := Finset.sum_le_sum hpoint
    _ = r * (∑ i ∈ I, B i) + (∑ i ∈ I, (A i - r)) * b := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    _ ≤ r * j + (q * (b₀ - r)) * b :=
      Nat.add_le_add (Nat.mul_le_mul_left _ htB) (Nat.mul_le_mul_right _ hrest)
    _ = q * b₀ * b + r * t := by
      rw [← h₁, Nat.mul_add]
      have hsplit := Nat.sub_add_cancel hr
      nlinarith only [congrArg (fun z : ℕ => q * z * b) hsplit]

end Erdos361
