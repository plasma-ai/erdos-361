module

public import Erdos361.UpperBound.General.RankAggregation

/-! # Finite rank choices for a divisibility class -/

@[expose] public section

namespace Erdos361

/-- Test all divisors of the quotient order that can miss a target in the class. -/
def classRankTestDivisors (D e : ℕ) : Finset ℕ :=
  (Finset.Icc 2 e).filter fun d => d ∣ e ∧ ¬ d ∣ D

/-- A finite test for a bounded-order repeat arity. -/
def ClassRepeatRankOK (D e j k : ℕ) : Prop :=
  ∀ d ∈ classRankTestDivisors D e, halfSupportRank e d ≤ k * (j * d / e)

/-- Use the least passing positive arity through `K`, with `0` when none passes. -/
noncomputable def classRepeatArity (D e j K : ℕ) : ℕ := by
  classical
  let C := (Finset.Icc 1 K).filter fun k => ClassRepeatRankOK D e j k
  exact if h : C.Nonempty then C.min' h else 0

/-- The selected positive arity passes every divisor actually missing the target. -/
theorem classRepeatArity_spec {D e j K n : ℕ} (he : 0 < e) (hD : D ∣ n)
    (hk : 0 < classRepeatArity D e j K) :
    ∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ n →
      halfSupportRank e d ≤ classRepeatArity D e j K * (j * d / e) := by
  classical
  dsimp only [classRepeatArity] at hk ⊢
  split at hk
  next h =>
    rw [dite_eq_left h]
    have hp := (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
    intro d hd hde hdn
    exact hp d (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hd, Nat.le_of_dvd he hde⟩, hde, fun h => hdn (h.trans hD)⟩)
  next => omega

/-- A finite test for all occupied pairs with the proposed total rank. -/
def ClassPairedRanksOK (D e ν Q : ℕ) : Prop :=
  ∀ i ∈ Finset.Icc 1 ν, ∀ j ∈ Finset.Icc 1 ν, i + j = Q →
    ∀ d ∈ classRankTestDivisors D e, halfSupportRank e d ≤ i * d / e + j * d / e

/-- Select the least certified pair total at least `ν+1`. The total `2*ν+1`
always passes because no occupied pair has that sum. -/
noncomputable def classPairedRank (D e ν : ℕ) : ℕ := by
  classical
  let C := insert (2 * ν + 1) ((Finset.Icc (ν + 1) (2 * ν)).filter fun Q =>
    ClassPairedRanksOK D e ν Q)
  exact C.min' ⟨_, Finset.mem_insert_self _ _⟩

/-- The selected total lies beyond the occupied prefix and satisfies the finite pair test. -/
theorem classPairedRank_spec (D e ν : ℕ) :
    ν + 1 ≤ classPairedRank D e ν ∧ ClassPairedRanksOK D e ν (classPairedRank D e ν) := by
  classical
  unfold classPairedRank
  have hmem := Finset.min'_mem _ (⟨_, Finset.mem_insert_self _ _⟩ :
    (insert (2 * ν + 1) ((Finset.Icc (ν + 1) (2 * ν)).filter fun Q =>
      ClassPairedRanksOK D e ν Q)).Nonempty)
  rcases Finset.mem_insert.mp hmem with heq | hgood
  · rw [heq]
    refine ⟨by omega, ?_⟩
    intro i hi j hj hij
    have hi' := (Finset.mem_Icc.mp hi).2
    have hj' := (Finset.mem_Icc.mp hj).2
    omega
  · exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hgood).1).1, (Finset.mem_filter.mp hgood).2⟩

/-- A target in the certified class inherits the pair bound at each missing divisor. -/
theorem classPairedRank_le_of_dvd {D e ν n i j d : ℕ} (he : 0 < e) (hD : D ∣ n)
    (hi : i ∈ Finset.Icc 1 ν) (hj : j ∈ Finset.Icc 1 ν) (hij : i + j = classPairedRank D e ν)
    (hd : 1 < d) (hde : d ∣ e) (hdn : ¬ d ∣ n) :
    halfSupportRank e d ≤ i * d / e + j * d / e :=
  (classPairedRank_spec D e ν).2 i hi j hj hij d (Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hd, Nat.le_of_dvd he hde⟩, hde, fun h => hdn (h.trans hD)⟩)

end Erdos361
