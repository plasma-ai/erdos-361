module

public import Erdos361.Exact.TwoBandTerminal
import Erdos361.Exact.TwoBandTerminalBounds
import Erdos361.Exact.TwoBandSmallEightBound
import Erdos361.Exact.TwoBandSmallCoresEleven
import Erdos361.Exact.TwoBandSmallTablesRamp
import Erdos361.UpperBound.Rows.Row20.ShortTripledProfile
import Erdos361.UpperBound.Anchors.A15.TripledTailLimits
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.T6.PrimePowerTriples
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tripled pairs on both plateaus through the joint scale -/

@[expose] public section

open Filter
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Reciprocal

open Shared A15 Row20

/-- An actual order-eleven pair supplies both physical tails required by the
geometric comparison, through the upper endpoint of the joint range. -/
private theorem two_band_tripled_eleven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t u : ℝ} (Q : ActualShortTripledPair U S P a t u 11)
    (hP : StandingProfile U S P a) (hx₀ : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (ha : shortStart ≤ a) (haU : a ≤ highStart) (hbudget : 3 * (t + u) ≤ 1 + a) : P anchor < benchmark := by
  obtain ⟨hcore, hslots⟩ : (Q.leftLabels + Q.rightLabels).card = 4 ∧ Q.leftLabels.card + Q.rightLabels.card = 5 := by
    rcases Q.ranks with h8 | ⟨-, hcore, hslots⟩ | ⟨hdeep, -, -⟩
    · exact ((by decide : (11 : ℕ) ≠ 8) h8).elim
    · exact ⟨hcore, hslots⟩
    · exact ((by decide : 11 ∉ rampTripledDeepOrders) hdeep).elim
  have ha₀ : 0 < a := (by norm_num [shortStart] : 0 < shortStart).trans_le ha
  have hx := Row2.minimumPeriod hP hx₀ ha₀
  have hQ : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 11 ∣ leastPositive (S n) ∧
      (rowResidues (S n) (leastPositive (S n)) (Q.smaller n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 11) = Q.leftLabels ∧
      (rowResidues (S n) (leastPositive (S n)) (Q.larger n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 11) = Q.rightLabels := by
    filter_upwards [hx₀, Q.labels] with n hxₙ hlabel
    exact ⟨hxₙ, hlabel.1, hlabel.2.2⟩
  have hslots' : (Q.leftLabels.card : ℝ) + Q.rightLabels.card = 5 := by exact_mod_cast hslots
  have hsmall : (Q.leftLabels.card : ℝ) + Q.rightLabels.card - 1 ≤ (4 / 11 : ℝ) * (11 : ℕ) := by
    rw [hslots']
    norm_num
  let D := Q.leftLabels + Q.rightLabels
  have htail (k : ℕ) (hk : 0 < k) (R : Finset (ZMod 11))
      (hR : sumFinset (fun _ : Fin k => D) = R) {K : ℝ} (hK : (k : ℝ) * (t + u) < K) :
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, K * n ≤ z → (z : ZMod 11) ∈ R → z ∈ S n := by
    have hmem : ∀ᶠ n : ℕ in U, ∀ r ∈ R, ∀ z : ℕ, (z : ZMod 11) = r → K * n ≤ z → z ∈ S n := by
      refine R.eventually_all.mpr fun r hr => ?_
      have hR' : r ∈ sumFinset (fun _ : Fin k => Q.leftLabels + Q.rightLabels) := by rwa [← hR] at hr
      have hl := (repeated_core_profile_tails Q.order_pos hx hP.le_atTop Q.smaller_limit Q.larger_limit
        Q.left_mass Q.right_mass hQ hsmall Q.excess hk hR').1
      have heq : (k : ℝ) * (t + u) + (K - k * (t + u)) = K := by ring
      have hrun := hl _ (sub_pos.mpr hK)
      rw [heq] at hrun
      simpa only [one_mul] using hrun
    filter_upwards [hmem] with n hn z hz hr
    exact hn _ hr z rfl hz
  have haU' : a ≤ 1223 / 29260 := haU
  have hcut : t + u < (7 / 20 : ℝ) := by linarith only [haU', hbudget]
  have hOne : sumFinset (fun _ : Fin 1 => D) = D := by
    change (0 : Finset (ZMod 11)) + D = D
    simp
  have hTwo : sumFinset (fun _ : Fin 2 => D) = D + D := by
    change (0 : Finset (ZMod 11)) + D + D = D + D
    simp
  have hOneTail := htail 1 (by decide) D hOne (K := 7 / 20) (by simpa using hcut)
  have hTwoTail := htail 2 (by decide) (D + D) hTwo (K := 7 / 10) (by
    norm_num
    linarith only [hcut])
  have hFull : ∀ᶠ n : ℕ in U, ShortElevenTails (S n) n D := by
    filter_upwards [hOneTail, hTwoTail] with n h1 h2
    refine ⟨fun z hz hr => h1 z ?_ hr, fun z hz hr => h2 z ?_ hr⟩
    · have h : (7 : ℝ) * n ≤ 20 * z := by exact_mod_cast hz
      linarith only [h]
    · have h : (7 : ℝ) * n ≤ 10 * z := by exact_mod_cast hz
      linarith only [h]
  have hzero : (0 : ZMod 11) ∈ D := Finset.mem_add.mpr ⟨0, Q.left_zero, 0, Q.right_zero, zero_add _⟩
  have hperiod : ∀ᶠ n : ℕ in U, (leastPositive (S n) : ZMod 11) = 0 :=
    Q.labels.mono fun _ h => (ZMod.natCast_eq_zero_iff _ _).mpr h.1
  exact two_band_order_eleven_lt hP ha haU hzero hcore Q.omits (Q.labels.mono fun _ h => h.2.1) hperiod hFull

/-- At either endpoint a violating pair forces a strict deficit at
the later cutoff. The window bound holds through three tenths. -/
theorem two_band_small_joint {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a B : ℝ} (D : TwoBandTerminal U S P a B)
    (hl : 414127999 / 32541250000 ≤ a) (hu : a ≤ 1223 / 29260) :
    ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u ≤ 3 / 10 → v ≤ 3 / 10 → 3 * (u + v) ≤ 1 + a →
      windowMass P a u + windowMass P a v ≤ 4 / 11 * a := by
  have hP := D.hP
  have hmin := D.hS.mono fun _ hn => hn.2
  have ha : shortStart ≤ a := hl
  have haU : a ≤ highStart := hu
  have ha₀ : 0 < a := by linarith only [hl]
  have hex : benchmark ≤ P anchor := D.later
  have ordered (t u : ℝ) (ht : 0 ≤ t) (htu : t ≤ u) (hur : u ≤ right)
      (hb : 3 * (t + u) ≤ 1 + a) : windowMass P a t + windowMass P a u ≤ 4 / 11 * a := by
    by_contra! hviol
    obtain ⟨e, ⟨Q⟩⟩ := exists_actualShortTripledPair hP ha₀ D.hS ht htu hb hviol
    apply hex.not_gt
    rcases Q.ranks with he | ⟨he, -, -⟩ | ⟨horder, -, -⟩
    · subst e
      exact two_band_eight Q.orderEight hP D.hS haU hur
    · subst e
      exact two_band_tripled_eleven Q hP hmin ha haU hb
    by_cases h13 : e = 13
    · subst e
      exact Deep13.profile_lt_of_order13 Q hP hmin ha haU hb
    by_cases h17 : e = 17
    · subst e
      exact Deep17.profile_lt_of_order17 Q hP hmin ha haU hb
    by_cases h19 : e = 19
    · subst e
      exact Deep19.profile_lt_of_order19 Q hP hmin ha haU hb
    by_cases hprime : e = 23 ∨ e = 29 ∨ e = 41
    · exact DeepPrime.profile_lt_of_prime hprime Q hP hmin ha haU hb
    have he : e ∈ DeepPrime.compositeOrders := by
      simp only [rampTripledDeepOrders, Finset.mem_insert, Finset.mem_singleton] at horder
      simp only [DeepPrime.compositeOrders, List.mem_cons, List.not_mem_nil, or_false]
      omega
    exact DeepPrime.profile_lt_of_composite he Q hP D.hS ha haU hb
  intro u v hu hv hur hvr hb
  rcases le_total u v with h | h
  · exact ordered u v hu h hvr hb
  · rw [add_comm]
    exact ordered v u hv h hur (by simpa only [add_comm] using hb)

end Erdos361.Reciprocal
