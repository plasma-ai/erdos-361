module

public import Erdos361.Exact.TwoBandTerminal
import Erdos361.Exact.FifthsStability
import Erdos361.Exact.FinalSwitchProfile
import Erdos361.UpperBound.Rows.Row2.Assembly
import Erdos361.UpperBound.Rows.Row20.Main
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Passing from a plateau cutoff to its terminal profile

Equality propagates to the relevant right endpoint by monotonicity.
For large minima the same upper bound holds at the later endpoint
even on multiples of 420. A full zero label leaves no flat interval,
so that alternative can occur only at the endpoint itself.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s B : ℝ}

/-- The right endpoint of the plateau bounds every shorter prefix. -/
theorem two_band_terminal (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) (ha : 0 ≤ a)
    (hB : (B = 83 / 280 ∧ ∀ᶠ n in U, ¬ 11 ∣ n) ∨ (B = 921 / 3080 ∧ ∀ᶠ n in U, 11 ∣ n))
    (hu : s ≤ B) (hm : 3 / 56 ≤ P s) : TwoBandTerminal U S P a B ∧ P s = 3 / 56 := by
  have hbound : P B ≤ 3 / 56 := by
    rcases hB with ⟨rfl, _⟩ | ⟨rfl, h11⟩
    · have hrow := Row20.holds (83 / 280) (by norm_num) (by norm_num)
      have h := profileLeOfThreshold (U : Filter ℕ) S P 420 (83 / 280) _
        hP.toIsProfile (by norm_num) ((hS.mono fun _ hn => hn.1).and hP.omits) hrow
      norm_num at h
      exact h
    · have h4620 : ∀ᶠ n in U, 4620 ∣ n := by
        filter_upwards [hS, h11] with n hn hn'
        exact (show Nat.Coprime 420 11 by decide).mul_dvd_of_dvd_of_dvd hn.1 hn'
      have hrow := Row2.holds (921 / 3080) (by norm_num) (by norm_num)
      have h := profileLeOfThreshold (U : Filter ℕ) S P 4620 (921 / 3080) _
        hP.toIsProfile (by norm_num) (h4620.and hP.omits) hrow
      norm_num at h
      exact h
  have hs := profile_monotone hP.toIsProfile hu
  exact ⟨⟨hP, hS, ha, hB, hbound.antisymm (hm.trans hs)⟩, (hs.trans hbound).antisymm hm⟩

theorem TwoBandTerminal.later (D : TwoBandTerminal U S P a B) :
    3 / 56 ≤ P (921 / 3080) := by
  rw [← D.hm]
  apply profile_monotone D.hP.toIsProfile
  rcases D.hB with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith only [h]

/-- The exterior bound at the later endpoint needs no factor eleven. -/
theorem TwoBandTerminal.exterior (D : TwoBandTerminal U S P a B)
    (hl : 151 / 2310 ≤ a) : P (921 / 3080) = 3 / 56 := by
  have hu : a ≤ 921 / 3080 := by
    by_contra! h
    have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale _ h.le
    linarith only [hz, D.later]
  have h := Row20.anchor_exterior Row20.lowerExterior A15.doubledGate
  exact (h.profile_le D.hP D.hS hl hu).antisymm D.later

/-- The zero class is full at the actual cutoff. If it were shorter
than the endpoint, its mass would increase strictly between the two. -/
theorem TwoBandTerminal.zero (D : TwoBandTerminal U S P a B) (hl : 2 / 7 < s)
    (hu : s ≤ B) (hm : P s = 3 / 56) {μ lam : ZMod 11 → ℝ}
    (hL : LabelProfile U S (3 / 10) 11 μ lam) (he : μ 0 = 3 / 10) :
    B = s ∧ ∃ ν κ : ZMod 11 → ℝ, LabelProfile U S s 11 ν κ ∧ ν 0 = s := by
  have hs : 0 ≤ s := by linarith
  obtain ⟨ν, κ, hK, hν⟩ := (full_zero_label_at D.hP (D.hS.mono fun _ hn => hn.2)
    D.ha (by norm_num) hL he (hs.trans hu)).2
  have heq : B = s := by
    by_contra h
    have := final_strict_of_full_label D.hP hK hν hs (hu.lt_of_ne (Ne.symm h))
    exact this.ne (hm.trans D.hm.symm)
  rw [← heq]
  exact ⟨rfl, ν, κ, hK, hν⟩

end Erdos361.Reciprocal
