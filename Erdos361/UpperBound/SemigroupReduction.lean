module

public import Erdos361.UpperBound.RationalReduction
import Mathlib.Tactic.Linarith

/-! # Low-cutoff upper bounds for additive submonoids -/

@[expose] public section

namespace Erdos361

/-- The proposed upper bound at one cutoff for sets allowing repeated summands. -/
def RepetitionUpperAt (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    (repetitionMaximum ⌊s * n⌋₊ n : ℝ) ≤ n * (lowCutoffCandidate s n + ε)

/-- The proposed low-cutoff upper bound for sets allowing repeated summands. -/
def LowCutoffRepetitionUpper : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → RepetitionUpperAt s

private theorem distinct_repetition_upper_iff_at (s : ℝ) (hu : s ≤ 1 / 2) :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      (maximumSizeReal s n : ℝ) ≤ n * (lowCutoffCandidate s n + ε)) ↔ RepetitionUpperAt s := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hbound : (repetitionMaximum ⌊s * n⌋₊ n : ℝ) ≤ maximumSizeReal s n := by
      exact_mod_cast repetitionMaximum_le_intervalMaximumSize ⌊s * n⌋₊ n
    exact hbound.trans (hN n hn)
  · intro h ε hε
    have he : 0 < ε / 2 := by linarith
    obtain ⟨N, hN⟩ := h (ε / 2) he
    obtain ⟨M, _, hM⟩ := intervalMaximumSize_le_repetitionMaximum_eventually (ε / 2) he
    refine ⟨max N M, fun n hn => ?_⟩
    have hfloor : ⌊s * n⌋₊ ≤ n := by
      apply Nat.floor_le_of_le
      simpa using mul_le_mul_of_nonneg_right (show s ≤ 1 by linarith) (Nat.cast_nonneg n)
    have htransfer : (maximumSizeReal s n : ℝ) ≤ repetitionMaximum ⌊s * n⌋₊ n + ε / 2 * n :=
      hM n ((le_max_right ..).trans hn) _ hfloor
    nlinarith [hN n ((le_max_left ..).trans hn)]

theorem lowCutoffUpper_iff_repetition : LowCutoffUpper ↔ LowCutoffRepetitionUpper :=
  ⟨fun h s hs hu => (distinct_repetition_upper_iff_at s hu).mp (h s hs hu),
   fun h s hs hu => (distinct_repetition_upper_iff_at s hu).mpr (h s hs hu)⟩

/-- Number of positive members of an additive submonoid through the endpoint. -/
noncomputable def semigroupPrefixCard (S : AddSubmonoid ℕ) (E : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 E).filter (· ∈ S)).card

/-- A finite upper bound on the repetition maximum is equivalent to the same bound on every
submonoid omitting the target. -/
theorem repetitionMaximum_le_iff_semigroupPrefixCard_le (E n k : ℕ) :
    repetitionMaximum E n ≤ k ↔ ∀ S : AddSubmonoid ℕ, n ∉ S → semigroupPrefixCard S E ≤ k := by
  classical
  constructor
  · intro h S hn
    let B := (Finset.Icc 1 E).filter (· ∈ S)
    have hBS : (B : Set ℕ) ⊆ S := fun _ hx => (Finset.mem_filter.mp hx).2
    have hmiss : n ∉ AddSubmonoid.closure (B : Set ℕ) :=
      fun hm => hn (AddSubmonoid.closure_le.mpr hBS hm)
    apply le_trans (b := repetitionMaximum E n) _ h
    exact Finset.le_sup (s := (Finset.Icc 1 E).powerset.filter
      (fun A : Finset ℕ => n ∉ AddSubmonoid.closure (A : Set ℕ))) (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset ..), hmiss⟩)
  · intro h
    apply Finset.sup_le
    intro A hA
    obtain ⟨hAE, hmiss⟩ := Finset.mem_filter.mp hA
    apply le_trans _ (h _ hmiss)
    exact Finset.card_le_card (fun x hx => Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mp hAE hx, AddSubmonoid.subset_closure hx⟩)

/-- The proposed bound on all additive submonoids omitting the target at one cutoff. -/
def SemigroupUpperAt (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ S : AddSubmonoid ℕ, n ∉ S →
    (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ) ≤ n * (lowCutoffCandidate s n + ε)

/-- The proposed bound directly on all additive submonoids omitting the target. -/
def LowCutoffSemigroupUpper : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → SemigroupUpperAt s

private theorem repetition_semigroup_upper_iff_at (s : ℝ) : RepetitionUpperAt s ↔ SemigroupUpperAt s := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn S hmiss => ?_⟩
    have hcard := (repetitionMaximum_le_iff_semigroupPrefixCard_le ⌊s * n⌋₊ n _).mp le_rfl S hmiss
    exact (Nat.cast_le.mpr hcard).trans (hN n hn)
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨max N 1, fun n hn => ?_⟩
    have hbound := hN n ((le_max_left ..).trans hn)
    have hpos : 0 < n := by omega
    have hzero := hbound ⊥ (by simpa [AddSubmonoid.mem_bot] using hpos.ne')
    have hnonneg := (Nat.cast_nonneg _).trans hzero
    apply le_trans _ (Nat.floor_le hnonneg)
    apply Nat.cast_le.mpr
    exact (repetitionMaximum_le_iff_semigroupPrefixCard_le _ _ _).mpr
      (fun S hmiss => Nat.le_floor (hbound S hmiss))

theorem lowCutoffUpper_iff_semigroup : LowCutoffUpper ↔ LowCutoffSemigroupUpper :=
  lowCutoffUpper_iff_repetition.trans
    ⟨fun h s hs hu => (repetition_semigroup_upper_iff_at s).mp (h s hs hu),
     fun h s hs hu => (repetition_semigroup_upper_iff_at s).mpr (h s hs hu)⟩

/-- The direct submonoid bound restricted to positive rational cutoffs through one half. -/
def RationalCutoffSemigroupUpper : Prop :=
  ∀ q : ℚ, 0 < q → q ≤ 1 / 2 → SemigroupUpperAt q

/-- The full explicit asymptotic formula is equivalent to the direct submonoid upper
bound at every positive rational cutoff through one half. -/
theorem generalLeadingTerm_iff_rationalCutoffSemigroupUpper :
    GeneralLeadingTerm ↔ RationalCutoffSemigroupUpper := by
  rw [generalLeadingTerm_iff_rationalCutoffUpper]
  have hhalfcast : (((1 / 2 : ℚ) : ℝ)) = (1 / 2 : ℝ) := by norm_num
  have pointwise (q : ℚ) (hu : q ≤ 1 / 2) := (distinct_repetition_upper_iff_at (q : ℝ)
    (hhalfcast ▸ Rat.cast_le.mpr hu)).trans (repetition_semigroup_upper_iff_at q)
  exact ⟨fun h q hq hu => (pointwise q hu).mp (h q hq hu),
    fun h q hq hu => (pointwise q hu).mpr (h q hq hu)⟩

end Erdos361
