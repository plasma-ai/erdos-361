module

public import Erdos361.UpperBound.General.Windows
import Erdos361.Exact.TwoBandDoubledEleven
import Erdos361.Exact.TwoBandDoubledNine
import Erdos361.Exact.TwoBandDoubledPrime
import Erdos361.Exact.TwoBandDoubledPrimes
import Erdos361.Exact.TwoBandDoubledRank
import Erdos361.UpperBound.Anchors.A15.DoubledProfile
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # The doubled pair at equality on the two-sevenths plateau -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared T6 A15

/-- A violating doubled pair forces a saturated odd quotient.
The strict zero-class bound leaves a deficit in every quotient. -/
theorem two_band_doubled {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hm : P (921 / 3080) = 3 / 56) (hl : 27 / 1000 < a) : WindowPairCap P a := by
  intro t u ht hu hbudget
  by_contra! hstrict
  have hclass := hS.mono fun _ hn => hn.1
  have hy := leastPositive_actualPeriod hP (by linarith)
  obtain ⟨d, L, b, θ, hd, hd420, hL₀, hL, hmiss, hc, hθ, hraw⟩ :=
    exists_contracted_doubled_tails_of_excess hP hy hclass ht hu hbudget hstrict
  have hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = b := hraw.mono fun _ hn => hn.2.1
  have htail (r : ZMod d) (hr : r ∈ L) : ProfileTail U S (1 : ZMod d) r (1 / 2 - a) := by
    intro ε hε
    filter_upwards [hraw, hθ.eventually (gt_mem_nhds hε), hP.le_atTop (eventually_gt_atTop 0)] with n hn hθn hn₀
    intro z hz hzH
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
    have herr := (div_lt_iff₀ hnR).mp hθn
    have hstart : t + u - 3 * a / 2 ≤ (1 / 2 : ℝ) - a := by linarith only [hbudget]
    have hz' : (z : ZMod d) = r := by simpa only [one_mul] using hz
    exact hn.2.2 z (hz'.symm ▸ hr)
      (by linarith only [hzH, herr, mul_le_mul_of_nonneg_right hstart hnR.le])
  apply hm.not_lt
  by_cases hex : d ∈ ([9, 11, 13, 17, 19] : List ℕ)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
    rcases hex with rfl | rfl | rfl | rfl | rfl
    · exact two_band_doubled_nine hP hl L b hL₀ hL hmiss hclass hb htail
    · exact two_band_doubled_prime (by decide) two_band_doubled_eleven hP hl
        L b hL₀ hL hmiss hb htail
    · exact two_band_doubled_prime (by decide) two_band_doubled_thirteen hP hl
        L b hL₀ hL hmiss hb htail
    · exact two_band_doubled_prime (by decide) two_band_doubled_seventeen hP hl
        L b hL₀ hL hmiss hb htail
    · exact two_band_doubled_prime (by decide) two_band_doubled_nineteen hP hl
        L b hL₀ hL hmiss hb htail
  exact two_band_doubled_rank hP hclass hl L b hd hd420 hex hL₀ hL hc hb htail

end Erdos361.Reciprocal
