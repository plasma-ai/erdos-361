module

public import Erdos361.Certificates.Row0PrimeConductors.Data
import Erdos361.Certificates.Row0PrimeConductors.Sound
import Mathlib.Tactic.NormNum

/-! # Certified rank bounds and onset endpoints of the row-zero prime conductors -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Row0PrimeConductors

/-- The zero-tail ceilings at the five primes `17, 19, 23, 29, 31`. -/
def ceiling (p : ℕ) : ℚ :=
  if p = 23 then 29 / 150 else if p = 29 then 32 / 165 else if p = 31 then 4 / 21 else 1 / 5

/-- The certified rank duals of each prime. -/
def duals (p : ℕ) : List RankDual :=
  if p = 17 then duals17 else if p = 19 then duals19 else if p = 23 then duals23
  else if p = 29 then duals29 else duals31

/-- The certified lower bound on the sum of `J` normalized onsets at prime `p`. -/
def lower (p J : ℕ) : ℚ := ((duals p).getD J (NQ.ofNat 0, [])).1.val

/-- The kernel numeral for the ceiling has the ceiling's value. -/
def ceilingNQ (p : ℕ) : NQ :=
  if p = 23 then ⟨29, 149⟩ else if p = 29 then ⟨32, 164⟩ else if p = 31 then ⟨4, 20⟩ else ⟨1, 4⟩

/-- Each prime table passes the checker at its ceiling. -/
private theorem duals_ok {p : ℕ} (hp : p ∈ ({17, 19, 23, 29, 31} : Finset ℕ)) :
    primeOK p ⟨7, 29⟩ (ceilingNQ p) ⟨1, 29⟩ (duals p) = true ∧
      (ceilingNQ p).val = ceiling p := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by simpa [duals, ceilingNQ] using duals17_ok,
      by norm_num [ceilingNQ, ceiling, NQ.val, NQ.den]⟩
  · exact ⟨by simpa [duals, ceilingNQ] using duals19_ok,
      by norm_num [ceilingNQ, ceiling, NQ.val, NQ.den]⟩
  · exact ⟨by simpa [duals, ceilingNQ] using duals23_ok,
      by norm_num [ceilingNQ, ceiling, NQ.val, NQ.den]⟩
  · exact ⟨by simpa [duals, ceilingNQ] using duals29_ok,
      by norm_num [ceilingNQ, ceiling, NQ.val, NQ.den]⟩
  · exact ⟨by simpa [duals, ceilingNQ] using duals31_ok,
      by norm_num [ceilingNQ, ceiling, NQ.val, NQ.den]⟩

/-- Below the three-slot cap, every nonnegative rank vector satisfying the rank-word rows sums
to at least the certified lower bound. -/
theorem rankLower {p J : ℕ} (hp : p ∈ ({17, 19, 23, 29, 31} : Finset ℕ)) (hJ : 3 * J + 2 ≤ p)
    {v : ℕ → ℝ} (hv : WordRows p J v) : (lower p J : ℝ) ≤ ∑ j ∈ Finset.range J, v j :=
  dualOK_sound (primeOK_sound (duals_ok hp).1 hJ).1 hv

/-- Below the three-slot cap, the onset envelope stays below `1/30` at both ends of the
zero-tail onset interval `[0, ceiling p]`. -/
theorem endpoints {p J : ℕ} (hp : p ∈ ({17, 19, 23, 29, 31} : Finset ℕ)) (hJ : 3 * J + 2 ≤ p) :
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

end Erdos361.Certificates.Row0PrimeConductors
