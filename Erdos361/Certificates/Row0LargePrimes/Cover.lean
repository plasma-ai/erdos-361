module

public import Erdos361.Certificates.Row0LargePrimes.Data
import Erdos361.Certificates.Row0PrimeConductors.Sound
import Mathlib.Tactic.NormNum

/-! # Certified rank bounds and onset endpoints of the row-zero conductors at 37, 41, 43 and 47

The primes `37, 41, 43, 47` of the conductor table of the small-scale cells
(`SmallScale.conductorTable`), with the ceilings `7/37, 13/69, 18/95, 16/85` there. The checker
and its soundness are those of `Row0PrimeConductors`. -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Row0LargePrimes

open Row0PrimeConductors

/-- The zero-tail ceilings at the four primes `37, 41, 43, 47`. -/
def ceiling (p : ℕ) : ℚ :=
  if p = 37 then 7 / 37 else if p = 41 then 13 / 69 else if p = 43 then 18 / 95 else 16 / 85

/-- The certified rank duals of each prime. -/
def duals (p : ℕ) : List RankDual :=
  if p = 37 then duals37 else if p = 41 then duals41 else if p = 43 then duals43 else duals47

/-- The certified lower bound on the sum of `J` normalized onsets at prime `p`. -/
def lower (p J : ℕ) : ℚ := ((duals p).getD J (NQ.ofNat 0, [])).1.val

/-- The kernel numeral for the ceiling has the ceiling's value. -/
def ceilingNQ (p : ℕ) : NQ :=
  if p = 37 then ⟨7, 36⟩ else if p = 41 then ⟨13, 68⟩ else if p = 43 then ⟨18, 94⟩
  else ⟨16, 84⟩

/-- Each prime table passes the checker at its ceiling. -/
private theorem duals_ok {p : ℕ} (hp : p ∈ ({37, 41, 43, 47} : Finset ℕ)) :
    primeOK p ⟨7, 29⟩ (ceilingNQ p) ⟨1, 29⟩ (duals p) = true ∧
      (ceilingNQ p).val = ceiling p := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨by simpa [duals, ceilingNQ] using duals37_ok,
      by norm_num [ceilingNQ, ceiling, NQ.val, NQ.den]⟩
  · exact ⟨by simpa [duals, ceilingNQ] using duals41_ok,
      by norm_num [ceilingNQ, ceiling, NQ.val, NQ.den]⟩
  · exact ⟨by simpa [duals, ceilingNQ] using duals43_ok,
      by norm_num [ceilingNQ, ceiling, NQ.val, NQ.den]⟩
  · exact ⟨by simpa [duals, ceilingNQ] using duals47_ok,
      by norm_num [ceilingNQ, ceiling, NQ.val, NQ.den]⟩

/-- Below the three-slot cap, every nonnegative rank vector satisfying the rank-word rows sums
to at least the certified lower bound. -/
theorem rankLower {p J : ℕ} (hp : p ∈ ({37, 41, 43, 47} : Finset ℕ)) (hJ : 3 * J + 2 ≤ p)
    {v : ℕ → ℝ} (hv : WordRows p J v) : (lower p J : ℝ) ≤ ∑ j ∈ Finset.range J, v j :=
  dualOK_sound (primeOK_sound (duals_ok hp).1 hJ).1 hv

/-- Below the three-slot cap, the onset envelope stays below `1/30` at both ends of the
zero-tail onset interval `[0, ceiling p]`. -/
theorem endpoints {p J : ℕ} (hp : p ∈ ({37, 41, 43, 47} : Finset ℕ)) (hJ : 3 * J + 2 ≤ p) :
    max (((J : ℝ) + 1) * (7 / 30) - lower p J)
      (((J : ℝ) + 1) * (7 / 30) - (ceiling p : ℝ) / 2 - (1 - (ceiling p : ℝ)) * lower p J) ≤
      (p : ℝ) * (1 / 30) := by
  obtain ⟨hok, hC⟩ := duals_ok hp
  obtain ⟨-, h₀, h₁⟩ := primeOK_sound hok hJ
  have h₀' := endpointOK_sound h₀
  have h₁' := endpointOK_sound h₁
  have hs : ((⟨7, 29⟩ : NQ).val : ℝ) = 7 / 30 := by norm_num [NQ.val, NQ.den]
  have hB : ((⟨1, 29⟩ : NQ).val : ℝ) = 1 / 30 := by norm_num [NQ.val, NQ.den]
  have h0 : ((NQ.ofNat 0).val : ℝ) = 0 := by simp [NQ.val_ofNat]
  rw [hs, hB, h0] at h₀'
  rw [hs, hB, hC] at h₁'
  unfold lower
  exact max_le (by linarith only [h₀']) (by linarith only [h₁'])

end Erdos361.Certificates.Row0LargePrimes
