module

public import Erdos361.Exact.TwoBandTerminal
import Erdos361.Exact.TwoBandSmallEight
import Erdos361.Exact.TwoBandSmallFixedOrders
import Mathlib.Tactic.NormNum

/-! # Tripled pair bound at the right endpoint of the two-band plateau -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open A15 Row2

/-- Equality in the endpoint score still forces the fixed bound on every budgeted pair. -/
theorem two_band_small_fixed {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (D : TwoBandTerminal U S P a (921 / 3080))
    (hl : 414127999 / 32541250000 ≤ a) (hu : a ≤ 1223 / 29260) :
    ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u ≤ 921 / 3080 → v ≤ 921 / 3080 →
      3 * (u + v) ≤ 1 + a → windowMass P a u + windowMass P a v ≤ 179 / 500 * a := by
  have hP := D.hP
  have h11 := (D.hB.resolve_left (by norm_num)).2
  have hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n) := by
    filter_upwards [D.hS, h11] with n hn hn'
    exact ⟨(show Nat.Coprime 420 11 by decide).mul_dvd_of_dvd_of_dvd hn.1 hn', hn.2⟩
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) hl
  have hal : shortEnd ≤ a := hl
  have har : a ≤ highStart := hu
  have hex : bound ≤ P cutoff := D.hm.ge
  have hordered (t u : ℝ) (ht : 0 ≤ t) (htu : t ≤ u) (huc : u ≤ cutoff)
      (hb : 3 * (t + u) ≤ 1 + a) : windowMass P a t + windowMass P a u ≤ 179 / 500 * a := by
    by_contra! hviol
    obtain ⟨e, T, V, -, -, hT, hV, hzT, hzV, hcases⟩ :=
      exists_actualTripled_of_excess hP ha hS ht htu hb hviol
    have hQ : ∀ᶠ n : ℕ in U,
        ActualTripledQuotient (S n) n (leastPositive (S n)) e (T n) (V n) ∧
          SaturatedTripledRanks (S n) (leastPositive (S n)) e (T n) (V n) :=
      hcases.mono fun _ hn => ⟨hn.2.2.1, hn.2.2.2.1⟩
    by_cases h50 : e = 50
    · subst e
      have ha' : (Erdos361.Certificates.T6Order50.minimum : ℝ) ≤ a := by
        simpa [Erdos361.Certificates.T6Order50.minimum, shortEnd] using hal
      have hex' : 3 / 56 ≤ P (Erdos361.Certificates.T6Order50.cutoff : ℝ) := by
        simpa [Erdos361.Certificates.T6Order50.cutoff, cutoff, bound] using hex
      exact hviol.not_ge (T6.order50_profile_cap_at hP hS ha' hb hT hV hzT hzV hQ hex')
    obtain ⟨n, hn⟩ := hQ.exists
    rcases hn.2 with h₈ | ⟨hm, h₉, h₂₇, h₃₉, -, -⟩
    · exact hviol.not_ge (two_band_fixed_eight U S P a t u e T V hP hS hal har hex ht htu huc hb h₈ hT hV hzT hzV
        (hcases.mono fun _ hn => ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1⟩))
    · exact hviol.not_ge (fixed_deep_profile_cap hm h₉ h₂₇ h₃₉ h50 hP hS hal har hb hT hV hzT hzV hQ hex)
  intro t u ht hu htc huc hb
  rcases le_total t u with h | h
  · exact hordered t u ht h huc hb
  · simpa only [add_comm] using hordered u t hu h htc (by simpa only [add_comm] using hb)

end Erdos361.Reciprocal
