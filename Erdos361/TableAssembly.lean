module

public import Erdos361.Definitions
public import Erdos361.AffinePatterns
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Linarith

/-!
# Taking the best realizable score in each gcd class

Each entry in the finite list describes a mask, its required relation pattern,
and a rational estimate of its density. Once realizability depends only on the
gcd class, maximizing the scores produces one rational table for every modulus
in the tail. The two estimates have different mathematical sources: approximating
an optimal set gives a candidate, and repairing each accepted candidate gives an
avoiding set.
-/

@[expose] public section

namespace Erdos361

/-- Transfer two bounds on the realizable scores to one table on gcd classes. -/
theorem table_of_stable_scores {α : Type*} (models : Finset α) (score : α → ℚ)
    (realizable allowed : ℕ → α → Prop) (value : ℕ → ℚ) (ε : ℚ) {Q N : ℕ}
    (hstable : ∀ n ≥ N, ∀ a ∈ models, realizable n a ↔ allowed (n.gcd Q) a)
    (hcover : ∀ n ≥ N, ∃ a ∈ models, realizable n a ∧ value n ≤ score a + ε)
    (hrepair : ∀ n ≥ N, ∀ a ∈ models, realizable n a → score a ≤ value n + ε) :
    ∃ table : ℕ → ℚ, ∀ n ≥ N, |value n - table (n.gcd Q)| ≤ ε := by
  classical
  let feasible (g : ℕ) := models.filter (allowed g)
  refine ⟨fun g => if hs : (feasible g).Nonempty then (feasible g).sup' hs score else 0, ?_⟩
  intro n hn
  obtain ⟨a, ha, hreal, hvalue⟩ := hcover n hn
  have ha' : a ∈ feasible (n.gcd Q) :=
    Finset.mem_filter.mpr ⟨ha, (hstable n hn a ha).mp hreal⟩
  have hs : (feasible (n.gcd Q)).Nonempty := ⟨a, ha'⟩
  dsimp only
  rw [dite_eq_left hs, abs_le]
  have hlower := Finset.le_sup' score ha'
  have hupper : (feasible (n.gcd Q)).sup' hs score ≤ value n + ε := by
    apply Finset.sup'_le
    intro b hb
    obtain ⟨hb', hclass⟩ := Finset.mem_filter.mp hb
    exact hrepair n hn b hb' ((hstable n hn b hb').mpr hclass)
  constructor <;> linarith

/-- A phase vector realizes exactly the affine equalities indexed by `p`. -/
def RealizesPattern {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℤ) (w : ι → ℤ)
    (n : ℕ) (p : Finset ι) : Prop :=
  ∃ x : κ → ZMod n, ∀ i, i ∈ p ↔ ∑ j, (A i j : ZMod n) * x j = (w i : ZMod n)

/-- Finite rational estimates indexed by affine patterns give the table in
the challenge as soon as they attain both approximation bounds. The modulus
and the uniform feasibility cutoff are supplied by affine congruence counting. -/
theorem gcd_table_of_scored_patterns {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℤ) (w : ι → ℤ) (c ε : ℚ) (models : Finset (Finset ι × ℚ)) {N : ℕ}
    (hcover : ∀ n ≥ N, ∃ t ∈ models, RealizesPattern A w n t.1 ∧
      (maximumSize c n : ℚ) / n ≤ t.2 + ε)
    (hrepair : ∀ n ≥ N, ∀ t ∈ models, RealizesPattern A w n t.1 →
      t.2 ≤ (maximumSize c n : ℚ) / n + ε) :
    ∃ Q N : ℕ, 0 < Q ∧ 0 < N ∧ ∃ table : ℕ → ℚ, ∀ n ≥ N,
      |(maximumSize c n : ℚ) / n - table (n.gcd Q)| ≤ ε := by
  obtain ⟨Q, M, hQ, feasible, hstable⟩ := eventually_affine_pattern_feasibility A w
  let start := max 1 (max N M)
  have hN : N ≤ start := (le_max_left N M).trans (le_max_right 1 _)
  have hM : M ≤ start := (le_max_right N M).trans (le_max_right 1 _)
  refine ⟨Q, start, hQ, Nat.zero_lt_one.trans_le (le_max_left 1 _), ?_⟩
  exact table_of_stable_scores models Prod.snd
    (fun n t => RealizesPattern A w n t.1) (fun g t => feasible t.1 g)
    (fun n => (maximumSize c n : ℚ) / n) ε
    (fun n hn t _ => hstable n (hM.trans hn) t.1)
    (fun n hn => hcover n (hN.trans hn)) (fun n hn => hrepair n (hN.trans hn))

end Erdos361
