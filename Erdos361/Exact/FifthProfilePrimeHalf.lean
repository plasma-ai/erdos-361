module

public import Erdos361.UpperBound.Outer.LowBands.Band5Prime
import Erdos361.UpperBound.Outer.LowBands.Band5PhaseMass
import Mathlib.Tactic.Linarith

/-! # Half-full fibers on the exceptional prime branches of band five -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

/-- If two copies of the label complete the target with three row
labels, its fiber is at most half full. Counting from the first
occupied position then gives the sharper strip bound. -/
theorem fifth_profile_prime_half {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {p : ℕ} {A : Finset (ZMod p)} {b i : ZMod p}
    {μ z : ZMod p → ℝ}
    (hP : StandingProfile U S P a) (hs : 0 ≤ s) (hs' : s ≤ 1 / 5) (hp : 0 < p)
    (hL : LabelProfile U S s p μ z) (hZ : PositiveLabelOnsets U S s p A z) (hi : i ∈ A)
    (hA : ∀ᶠ n : ℕ in U, rowResidues (S n) p ⌊s * n⌋₊ = A)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod p) = b)
    (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n))
    (hword : WordSum A 3 (b - (i + i))) : μ i ≤ (s - z i) / 2 + a / 4 := by
  obtain ⟨m, hm, hlim⟩ := hZ i hi
  refine band5_labelMass_le_halfStrip hP hs hp hL hlim
    (hm.mono fun _ h => ⟨(mem_labelMembers.mp h.1).2.1, h.2⟩) ?_
  by_contra h
  have hmiss := eventually_not_wordSum_of_halfFull hP hs hp (k := 3) (r := i)
    (by push_cast; linarith)
    ((hx.and (Ultrafilter.eventually_not.mpr h)).mono fun _ hn =>
      ⟨hn.1.1, hn.1.2, lt_of_not_ge fun hle => hn.2 ⟨hn.1.1, hn.1.2, hle⟩⟩)
  obtain ⟨n, hn, hAn, hbn⟩ := (hmiss.and (hA.and hb)).exists
  rw [hAn, hbn] at hn
  exact hn hword

end Erdos361.Reciprocal
