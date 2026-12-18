/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Solution

/-!
# Statement check

Plasma AI adapted the imports and namespace and added the theorems below.
The definitions reproduce `FormalConjectures/ErdosProblems/361.lean` at
[revision 3fa74585](https://github.com/google-deepmind/formal-conjectures/blob/3fa745850e48108a793e2fd06e1e5560650a1a50/FormalConjectures/ErdosProblems/361.lean).
Run `lake env lean scripts/StatementCheck.lean` after building the project.
-/

@[expose] public section

namespace StatementCheck

def AvoidsSubsetSum (n : ℕ) (A : Finset ℕ) : Prop :=
  ∀ B ∈ A.powerset, n ≠ ∑ a ∈ B, a

instance (n : ℕ) (A : Finset ℕ) : Decidable (AvoidsSubsetSum n A) := by
  unfold AvoidsSubsetSum
  infer_instance

def maxSubsetSumAvoidingCard (N n : ℕ) : ℕ :=
  ((Finset.Icc 1 N).powerset.filter (AvoidsSubsetSum n)).sup Finset.card

noncomputable def subsetSumAvoidanceNumber (c : ℝ) (n : ℕ) : ℕ :=
  maxSubsetSumAvoidingCard ⌊c * n⌋₊ n

/-- The upstream and release definitions count exactly the same sets. -/
theorem subsetSumAvoidanceNumber_eq (c : ℝ) (n : ℕ) :
    subsetSumAvoidanceNumber c n = Erdos361.maximumSizeReal c n := by
  classical
  unfold subsetSumAvoidanceNumber maxSubsetSumAvoidingCard Erdos361.maximumSizeReal
  congr 1
  exact Finset.filter_congr fun A _ => by simp only [AvoidsSubsetSum, Erdos361.Avoids, ne_comm]

/-- The unique limiting profile applies to the upstream quantity at every positive real cutoff. -/
theorem limiting_profile (c : ℝ) (hc : 0 < c) :
    ∃! profile : ℕ → ℝ,
      (∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 0 < Q ∧ ∃ table : ℕ → ℚ, ∀ n : ℕ,
        |profile n - table (n.gcd Q)| ≤ ε) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        |(subsetSumAvoidanceNumber c n : ℝ) / n - profile n| ≤ ε := by
  simpa only [subsetSumAvoidanceNumber_eq] using Erdos361.limiting_profile c hc

/-- The explicit leading coefficient applies to the upstream quantity. -/
theorem leading_term (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      |(subsetSumAvoidanceNumber c n : ℝ) / n - Erdos361.leadingCoefficient c n| ≤ ε := by
  simpa only [subsetSumAvoidanceNumber_eq] using Erdos361.leading_term c ε hc hε

/-- A fixed positive period determines the leading coefficient through the gcd. -/
theorem leading_coefficient_gcd (c : ℝ) (hc : 0 < c) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ n : ℕ,
      Erdos361.leadingCoefficient c (n.gcd Q) = Erdos361.leadingCoefficient c n := by
  let s := min c (1 - c)
  refine ⟨Erdos361.constructionPeriod s, Erdos361.constructionPeriod_pos s, fun n => ?_⟩
  exact Erdos361.leadingCoefficient_gcd hc n

/-- The active construction indices give the least positive gcd period. -/
theorem least_gcd_period (c : ℝ) (hc : 0 < c) :
    IsLeast {q : ℕ | 0 < q ∧ ∀ n : ℕ,
      Erdos361.leadingCoefficient c (n.gcd q) = Erdos361.leadingCoefficient c n}
      (Erdos361.leadingCoefficientPeriod c) :=
  Erdos361.leadingCoefficientPeriod_isLeast hc

/-- The normalized upstream quantity has exactly the limits given by the coefficient. -/
theorem subsequential_limits (c : ℝ) (hc : 0 < c) :
    {x : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Filter.Tendsto (fun k => (subsetSumAvoidanceNumber c (φ k) : ℝ) / φ k)
        Filter.atTop (nhds x)} = Set.range (Erdos361.leadingCoefficient c) := by
  simpa only [subsetSumAvoidanceNumber_eq] using
    Erdos361.subsequentialLimits_eq_range_leadingCoefficient Erdos361.leading_term hc

/-- The normalized upstream quantity has no limit when `0 < c < 1`. -/
theorem no_limit {c : ℝ} (hc : 0 < c) (hu : c < 1) :
    ¬∃ L : ℝ, Filter.Tendsto (fun n : ℕ => (subsetSumAvoidanceNumber c n : ℝ) / n)
      Filter.atTop (nhds L) := by
  simpa only [subsetSumAvoidanceNumber_eq] using Erdos361.maximumSizeReal_no_limit hc hu

/-- The exact upper-range formula applies to the upstream quantity. -/
theorem eq_of_one_le {c : ℝ} (hc : 1 ≤ c) {n : ℕ} (hn : 0 < n) :
    subsetSumAvoidanceNumber c n = ⌊c * n⌋₊ - (n + 1) / 2 := by
  simpa only [subsetSumAvoidanceNumber_eq] using Erdos361.maximumSizeReal_eq_of_one_le hc hn

/-- For every fixed positive cutoff the direct count eventually equals the upstream quantity. -/
theorem eventual_exact (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      subsetSumAvoidanceNumber c n = Erdos361.Counts.directValue c n := by
  simpa only [subsetSumAvoidanceNumber_eq] using Erdos361.eventual_exact c hc

/-- After the linear and square-root terms the upstream quantity has bounded error. -/
theorem square_root_bound (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      |(subsetSumAvoidanceNumber c n : ℝ) - (Erdos361.leadingCoefficient c n * n +
        Erdos361.Counts.squareRootCorrection c n)| ≤ C := by
  simpa only [subsetSumAvoidanceNumber_eq] using Erdos361.square_root_bound c hc

/-- The finite search gives the entire upstream function, including the target zero. -/
theorem erdos_361 (c : ℝ) (hc : 0 < c) :
    subsetSumAvoidanceNumber c = fun n : ℕ => Erdos361.Exact.finiteMaximum ⌊c * n⌋₊ n :=
  (funext (subsetSumAvoidanceNumber_eq c)).trans (Erdos361.all_targets c hc)

end StatementCheck

#print axioms StatementCheck.subsetSumAvoidanceNumber_eq
#print axioms StatementCheck.limiting_profile
#print axioms StatementCheck.leading_term
#print axioms StatementCheck.leading_coefficient_gcd
#print axioms StatementCheck.least_gcd_period
#print axioms StatementCheck.subsequential_limits
#print axioms StatementCheck.no_limit
#print axioms StatementCheck.eq_of_one_le
#print axioms StatementCheck.eventual_exact
#print axioms StatementCheck.square_root_bound
#print axioms StatementCheck.erdos_361
