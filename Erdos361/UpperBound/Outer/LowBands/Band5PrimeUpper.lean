module

public import Erdos361.UpperBound.Outer.LowBands.Band5Upper
import Erdos361.Certificates.LowBandsDense.Band5Transport
import Erdos361.UpperBound.Outer.LowBands.Band5PrimeCertificate
import Erdos361.UpperBound.Outer.LowBands.Candidate
import Erdos361.UpperBound.Outer.Bands.CandidateRamps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-! # Transport of exceptional prime bounds on Band 5 -/

@[expose] public section

open Filter

namespace Erdos361

open Shared Certificates.Band5Transport

/-- The certified wide support estimates and the two-label ramp give the prime transport bound. -/
theorem bandFivePrimeBound : BandFivePrimeBound := by
  intro U S P a s p r hP has hau hs hs' _ hp _ hjoin hfib
  have hs0 : 0 ≤ s := by linarith
  have hbase : bandBase 5 s = max (1 / 42) (s - 1 / 6) := by norm_num [bandBase]
  have hflat : (1 / 42 : ℝ) ≤ max (bandBase 5 s) (primeRampScore p s) :=
    (show (1 / 42 : ℝ) ≤ bandBase 5 s by rw [hbase]; exact le_max_left _ _).trans (le_max_left _ _)
  have hgrowth : s - 1 / 6 ≤ max (bandBase 5 s) (primeRampScore p s) :=
    (show s - 1 / 6 ≤ bandBase 5 s by rw [hbase]; exact le_max_right _ _).trans (le_max_left _ _)
  rcases hp with rfl | rfl
  · have hp : Nat.Prime 11 := by norm_num
    let : Fact (Nat.Prime 11) := ⟨hp⟩
    by_cases hsu : s ≤ 4 / 21
    · rcases band5_prime_support_cases hP hau (by norm_num : (1 / 6 : ℝ) ≤ 4 / 21)
        (by norm_num : (4 / 21 : ℝ) ≤ 1 / 5) (Or.inl rfl) hfib with htwo | hwide
      · have hsmall := eventually_card_le_two_mono hsu htwo.2
        exact (profile_le_primeRampScore hP has (by norm_num)
          (by norm_num; linarith) ((hfib.and hsmall).mono fun _ h => ⟨h.1.2.1, h.1.2.2.1, h.2⟩)).trans
          (le_max_right _ _)
      · have h : (11 : ℝ) * P (4 / 21) ≤ (11 : ℝ) / 42 := by
          have hseg := band5_profile_le_transport_segment bound11_2 hp hP (by norm_num)
            (by norm_num : (4 / 21 : ℝ) ≤ 1 / 5) hau (by norm_num [segment11_2])
            (by norm_num [segment11_2]) (by norm_num [Segment.top, segment11_2]) hfib hwide
          norm_num [segment11_2] at hseg ⊢
          linarith
        linarith
    have hsu' : 4 / 21 ≤ s := le_of_not_ge hsu
    rcases band5_prime_support_cases hP has hs hs' (Or.inl rfl) hfib with htwo | hwide
    · exact htwo.1.trans (le_max_right _ _)
    by_cases hcut : s ≤ 26 / 135
    · have hseg := band5_profile_le_transport_segment bound11_0 hp hP hs0 hs' has
        (by simpa [segment11_0] using hsu') (by simpa [segment11_0] using hcut)
        (by simp [Segment.top, segment11_0, max_eq_right hsu']) hfib hwide
      have hramp := two_terms_le_primeRampScore (d := 11) (by norm_num) hs0
      norm_num [segment11_0] at hseg
      norm_num at hramp
      have hle : P s ≤ primeRampScore 11 s := by
        linarith [le_max_right (0 : ℝ) (s - 1 / 10)]
      exact hle.trans (le_max_right _ _)
    · have hseg := band5_profile_le_transport_segment bound11_1 hp hP hs0 hs' has
        (by simpa [segment11_1] using (le_of_not_ge hcut)) (by simpa [segment11_1] using hs')
        (by simp [Segment.top, segment11_1, max_eq_right hsu']) hfib hwide
      norm_num [segment11_1] at hseg
      exact (show P s ≤ s - 1 / 6 by linarith).trans hgrowth
  · have hp : Nat.Prime 13 := by norm_num
    rcases band5_prime_support_cases hP has hs hs' (Or.inr rfl) hfib with htwo | hwide
    · exact htwo.1.trans (le_max_right _ _)
    have hramp : (3 * s - 1 / 4) / 13 ≤ primeRampScore 13 s := by
      have h := three_terms_le_primeRampScore (d := 13) (by norm_num) hs0
      norm_num at h
      linarith [le_max_right (0 : ℝ) (s - 1 / 12), le_max_right (0 : ℝ) (s - 1 / 6)]
    by_cases hsu : s ≤ 4 / 21
    · by_cases hcut : s ≤ 47 / 252
      · have hseg := band5_profile_le_transport_segment bound13_2 hp hP hs0 hs' has
          (by simpa [segment13_2] using hs) (by simpa [segment13_2] using hcut)
          (by simp [Segment.top, segment13_2, max_eq_left hsu]) hfib hwide
        norm_num [segment13_2] at hseg
        exact (show P s ≤ 1 / 42 by linarith).trans hflat
      · have hseg := band5_profile_le_transport_segment bound13_3 hp hP hs0 hs' has
          (by simpa [segment13_3] using (le_of_not_ge hcut)) (by simpa [segment13_3] using hsu)
          (by simp [Segment.top, segment13_3, max_eq_left hsu]) hfib hwide
        norm_num [segment13_3] at hseg
        exact (show P s ≤ (3 * s - 1 / 4) / 13 by linarith).trans (hramp.trans (le_max_right _ _))
    have hsu' : 4 / 21 ≤ s := le_of_not_ge hsu
    by_cases hcut : s ≤ 23 / 120
    · have hseg := band5_profile_le_transport_segment bound13_0 hp hP hs0 hs' has
        (by simpa [segment13_0] using hsu') (by simpa [segment13_0] using hcut)
        (by simp [Segment.top, segment13_0, max_eq_right hsu']) hfib hwide
      norm_num [segment13_0] at hseg
      exact (show P s ≤ (3 * s - 1 / 4) / 13 by linarith).trans (hramp.trans (le_max_right _ _))
    · have hseg := band5_profile_le_transport_segment bound13_1 hp hP hs0 hs' has
        (by simpa [segment13_1] using (le_of_not_ge hcut)) (by simpa [segment13_1] using hs')
        (by simp [Segment.top, segment13_1, max_eq_right hsu']) hfib hwide
      norm_num [segment13_1] at hseg
      exact (show P s ≤ s - 1 / 6 by linarith).trans hgrowth

end Erdos361
