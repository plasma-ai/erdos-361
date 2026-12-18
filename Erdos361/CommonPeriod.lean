module

public import Erdos361.PatternFeasibility
import Mathlib.Algebra.GCDMonoid.Finset

public section

namespace Erdos361

/-- A finite family of eventual gcd-class polynomial formulas shares one period
and one cutoff. Each index keeps its own polynomial on each common gcd class. -/
theorem common_gcd_polynomials {α : Type*} (indices : Finset α) (count : α → ℕ → ℕ)
    (h : ∀ i ∈ indices, ∃ Q N : ℕ, 0 < Q ∧ ∃ p : ℕ → Polynomial ℤ, ∀ n ≥ N,
      (count i n : ℤ) = (p (n.gcd Q)).eval (n : ℤ)) :
    ∃ Q N : ℕ, 0 < Q ∧ ∃ p : α → ℕ → Polynomial ℤ, ∀ n ≥ N, ∀ i ∈ indices,
      (count i n : ℤ) = (p i (n.gcd Q)).eval (n : ℤ) := by
  classical
  choose period cutoff hpos poly hcount using fun i : ↥indices => h i i.property
  let Q := indices.attach.lcm period
  let N := indices.attach.sup cutoff
  have hQ : 0 < Q := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ => (hpos i).ne')
  refine ⟨Q, N, hQ, fun i g => if hi : i ∈ indices then
    poly ⟨i, hi⟩ (g.gcd (period ⟨i, hi⟩)) else 0, ?_⟩
  intro n hn i hi
  let j : ↥indices := ⟨i, hi⟩
  have hj : j ∈ indices.attach := Finset.mem_attach ..
  have hdiv : period j ∣ Q := Finset.dvd_lcm hj
  simp only [dite_eq_left hi]
  change (count j n : ℤ) = (poly j ((n.gcd Q).gcd (period j))).eval (n : ℤ)
  rw [gcd_class_gcd n hdiv]
  exact hcount j n ((Finset.le_sup (f := cutoff) hj).trans hn)

end Erdos361
