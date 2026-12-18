module

public import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.Anchors.A5.Donor
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 5 by the quarter bridge

At the Row 5 cutoff the pure triple in the quarter bridge has zero defect. The endpoint
`a = 59/560` belongs to piece L. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row5

open Shared

/-- QB with the least period cap on multiples of 420. -/
theorem profile_le_quarterBridge {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hcap : WindowPairCap P a) (ha₁ : 93 / 910 ≤ a) (ha₂ : a < 59 / 560) :
    P (59 / 140) ≤ 1 / 10 := by
  have ha : 0 < a := by linarith
  have hz₁ := leastWindow_one_le_of_pureTriple (s := 59 / 140) hP h420 ha
    (by linarith) (by linarith) (by linarith)
  refine profile_le_of_quarterBridge (D := 0) hP h420 hcap ha
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by simpa using hz₁) ?_ (Or.inr ?_)
  · rw [max_eq_right (by linarith)]
    linarith
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The lower quarter bridge, where the short donor can have product at most two. -/
theorem profile_le_quarterBridgeLower {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hcap : WindowPairCap P a) (ha₁ : 103 / 1015 ≤ a) (ha₂ : a ≤ 93 / 910) :
    P (59 / 140) ≤ 1 / 10 := by
  generalize hs : (59 / 140 : ℝ) = s
  have ha : 0 < a := by linarith
  have hy := leastPositive_actualPeriod hP ha
  refine le_of_not_gt fun hexcess => ?_
  obtain ⟨hsum, hz₃⟩ := fourLeastWindows (s := s) hP (by linarith)
  have hQ := leastWindow_pair (s := s) hcap ha.le (by linarith) (by linarith)
  have hz₁ := leastWindow_one_le_of_pureTriple (s := s) hP h420 ha
    (by linarith) (by linarith) (by linarith)
  have hz₃' : leastWindow P s a 3 = P (s - 3 * a) := by
    rw [hz₃]
    unfold leastWindowTop
    push_cast
    ring_nf
  rcases lt_or_ge a (2 * leastWindow P s a 0 + leastWindow P s a 2) with hU | hU
  · -- The repeated-top triple forces purity of the short donor.
    have hpack := shortDonor_le_of_repeatedTop hP h420 ha (s := s) (by linarith)
      (by linarith) (by linarith) (by linarith) hU
    rw [max_eq_right (by linarith)] at hpack
    have hU₂ := repeatedSlotTriple U S P a (fun n => leastPositive (S n)) a (s - 2 * a) s 1
      hP h420 hy (Or.inl rfl) (by linarith) (by linarith) (by linarith)
      (by push_cast; linarith) (fun h => absurd h (by norm_num))
    have hmax : max 0 (((1 - 2 * ((1 : ℕ) : ℝ)) * a + ((1 : ℕ) : ℝ) * min a (s - 2 * a - a) +
        ((1 : ℕ) : ℝ) * (s - 2 * a - (1 - ((1 : ℕ) : ℝ) * (s - 2 * a) -
          (3 - ((1 : ℕ) : ℝ)) * s + 2 * a))) / (((1 : ℕ) : ℝ) + 1)) ≤
        (4 * s - 1 - 6 * a) / 2 := by
      push_cast
      rw [min_eq_left (by linarith)]
      exact max_le (by linarith) (by linarith)
    have hU₂' : 2 * leastWindow P s a 0 + leastWindow P s a 2 ≤ a + (4 * s - 1 - 6 * a) / 16 := by
      simp only [leastWindow, leastWindowTop, Nat.cast_zero, Nat.cast_ofNat, zero_mul, sub_zero]
      push_cast at hU₂ hmax
      linarith
    linarith
  · -- Strict excess gives the mass needed to recover a filled interval at the higher cutoff.
    set p := P (s - 3 * a) with hpdef
    have hp : 1 / 10 - 11 * a / 12 < p := by linarith
    have hp₀ : 0 < p := by linarith
    obtain ⟨w, d, j, ρ, _, hw, hd, hj, hlo, hup, _, hblock⟩ :=
      shortDonor_levBlock (t := s - 3 * a) hP (by linarith) hp₀
    simp only [← hpdef] at hlo hup hblock
    have hdj : d * j < 3 := by
      have hdj' : ((d * j : ℕ) : ℝ) * p < 3 * p := by
        push_cast
        linarith
      exact_mod_cast (lt_of_mul_lt_mul_right hdj' hp₀.le)
    have htypes : (d = 1 ∧ j = 1) ∨ (d = 1 ∧ j = 2) ∨ (d = 2 ∧ j = 1) := by
      have hd₂ : d ≤ 2 := by nlinarith
      have hj₂ : j ≤ 2 := by nlinarith
      interval_cases d <;> interval_cases j <;> simp_all
    generalize hσ : (1 + 7 * a) / 4 = σ
    have hwin : P σ ≤ a := fourReversedWindows hcap ha.le
      (profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (by linarith))
      (by linarith) (by linarith)
    have hfillContradiction {d : ℕ} (hd : 0 < d) {c : ZMod d} {A Z : ℕ → ℝ} {α ζ : ℝ}
        (hA : Tendsto (fun n => A n / n) U (𝓝 α)) (hZ : Tendsto (fun n => Z n / n) U (𝓝 ζ))
        (hζ : σ < ζ) (hσs : a - 1 / 10 ≤ (σ - s) / d)
        (hσα : a - 1 / 10 ≤ (σ - α) / d)
        (hfill : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = c → A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n) :
        False := by
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
      set t := max s α with ht
      have htgap : a - 1 / 10 ≤ (σ - t) / d := by
        rw [ht]
        rcases le_total s α with h | h
        · rwa [max_eq_right h]
        · rwa [max_eq_left h]
      have htσ : t < σ := by
        have := (le_div_iff₀ hd').mp htgap
        have hprod : 0 < (a - 1 / 10) * (d : ℝ) := mul_pos (by linarith) hd'
        linarith
      set ε := min ((σ - t) / 2) ((P s - 1 / 10) / 2) with hε
      have hεpos : 0 < ε := lt_min (by linarith) (by linarith)
      have hεσ : ε ≤ (σ - t) / 2 := min_le_left _ _
      have hεP : ε ≤ (P s - 1 / 10) / 2 := min_le_right _ _
      have hts : s ≤ t := le_max_left _ _
      have htα : α ≤ t := le_max_right _ _
      have hstart : t + ε ≤ σ := by linarith
      have hmon := profile_monotone hP.toIsProfile
        (show s ≤ t + ε by linarith)
      have hfilled := A5.profile_add_le_of_fill hP.toIsProfile hd (s := t + ε) (t := σ)
        (by linarith) hstart hA hZ (by linarith) hζ hfill
      have hcost : ε / d ≤ ε := (div_le_iff₀ hd').mpr (by
        simpa using mul_le_mul_of_nonneg_left hd₁ hεpos.le)
      rw [show σ - (t + ε) = (σ - t) - ε by ring, sub_div] at hfilled
      linarith
    rcases htypes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 4 (by norm_num)
      norm_num at hA hZ hup hlo
      exact hfillContradiction (by norm_num) hA hZ (by linarith) (by norm_num; linarith)
        (by norm_num; linarith) hfill
    · obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 4 (by norm_num)
      norm_num at hA hZ hup hlo
      exact hfillContradiction (by norm_num) hA hZ (by linarith) (by norm_num; linarith)
        (by norm_num; linarith) hfill
    · obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 4 (by norm_num)
      norm_num at hA hZ hup hlo
      exact hfillContradiction (by norm_num) hA hZ (by linarith) (by norm_num; linarith)
        (by norm_num; linarith) hfill

end Erdos361.Row5
