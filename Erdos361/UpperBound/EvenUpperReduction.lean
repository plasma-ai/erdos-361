module

public import Erdos361.UpperBound.SemigroupReduction
public import Erdos361.UpperBound.HalfDensity
public import Erdos361.UpperBound.Irregularity
import Mathlib.Tactic.Linarith

/-! # The semigroup upper bound on even targets -/

@[expose] public section

namespace Erdos361

/-- At a reduced cutoff every submonoid omitting an odd target satisfies the proposed upper
bound at the finite endpoint, with zero rounding loss. -/
theorem odd_semigroupPrefixCard_upper {s : ℝ} (hs : 0 < s) (hu : s ≤ 1 / 2) {n : ℕ}
    (hodd : ¬ 2 ∣ n) (S : AddSubmonoid ℕ) (hmiss : n ∉ S) :
    (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ) ≤ n * lowCutoffCandidate s n := by
  let E := ⌊s * n⌋₊
  have hnR := Nat.cast_nonneg (α := ℝ) n
  have hfloor : (E : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg hs.le hnR)
  have hcap := mul_le_mul_of_nonneg_right hu hnR
  have hE : 2 * E ≤ n := by exact_mod_cast (show 2 * (E : ℝ) ≤ n by linarith)
  have hrep := repetitionMaximum_le_half hE
  have hcard := (repetitionMaximum_le_iff_semigroupPrefixCard_le E n _).mp le_rfl S hmiss
  have hcard' : 2 * (semigroupPrefixCard S E : ℝ) ≤ E := by
    exact_mod_cast (show 2 * semigroupPrefixCard S E ≤ E by omega)
  have hscore := mul_le_mul_of_nonneg_left (half_le_lowCutoffCandidate_odd hs hu hodd) hnR
  change (semigroupPrefixCard S E : ℝ) ≤ _
  linarith [mul_comm s (n : ℝ)]

/-- The proposed submonoid upper bounds restricted to even targets and reduced rational cutoffs. -/
def EvenRationalCutoffSemigroupUpper : Prop :=
  ∀ q : ℚ, 0 < q → q ≤ 1 / 2 → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, 2 ∣ n →
    ∀ S : AddSubmonoid ℕ, n ∉ S →
      (semigroupPrefixCard S ⌊(q : ℝ) * n⌋₊ : ℝ) ≤ n * (lowCutoffCandidate q n + ε)

/-- Only the even-target submonoid upper bounds at rational reduced cutoffs remain. -/
theorem generalLeadingTerm_iff_evenRationalCutoffSemigroupUpper :
    GeneralLeadingTerm ↔ EvenRationalCutoffSemigroupUpper := by
  rw [generalLeadingTerm_iff_rationalCutoffSemigroupUpper]
  constructor
  · intro h q hq hu ε he
    obtain ⟨N, hN⟩ := h q hq hu ε he
    exact ⟨N, fun n hn _ => hN n hn⟩
  · intro h q hq hu ε he
    obtain ⟨N, hN⟩ := h q hq hu ε he
    refine ⟨N, fun n hn S hmiss => ?_⟩
    by_cases heven : 2 ∣ n
    · exact hN n hn heven S hmiss
    · have hhalf : (q : ℝ) ≤ 1 / 2 := by
        simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hu
      have hbound := odd_semigroupPrefixCard_upper (by exact_mod_cast hq) hhalf heven S hmiss
      exact hbound.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he.le) (Nat.cast_nonneg n))

end Erdos361
