module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.Exact.FourthProfileTrimShortChecks
import Erdos361.Exact.FourthProfileTrimShortLev
import Erdos361.Exact.FourthProfileTrimShortMass
import Erdos361.UpperBound.Rows.Row4.LargeTripleClasses
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The two short bands at seven thirtieths

A lower bound from the mixed projection fixes the scale of the
shorter prefix. Only the equality case of its ninth sum has enough
mass left after removing the reflected intervals.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a p v : ℝ}

set_option maxHeartbeats 500000 in
/-- Count each residue separately between the two cutoffs. -/
private theorem fourth_short_gaps {d : ℕ} (hP : StandingProfile U S P a)
    (ha : 1 / 10 ≤ a) (hm : P (7 / 30) = 1 / 30) (hf : (4 / 30 - a) / 3 ≤ p)
    (hp : p = P (7 / 30 - a)) (hv : v ≤ 7 / 30 - 2 * a)
    (hl : (d : ℝ) * p ≤ v) (hu : v ≤ 2 * (d : ℝ) * p)
    (hn : ∀ᶠ n : ℕ in U, (n : ZMod d) = 0) (hfill : FourthShortFill U S a p v d)
    (h₈ : 8 * a + 6 * v + 2 * (d : ℝ) * p ≤ 1)
    (hcase : (d = 1 ∧ 1 ≤ 9 * a + 2 * v - 2 * p) ∨ d = 2) : False := by
  rcases hcase with ⟨rfl, h₉⟩ | rfl
  · obtain ⟨Q, hQ, hsum⟩ := Row4.exists_classMass hP.toIsProfile (d := 1)
    have hsum' (t : ℝ) : P t = Q 0 t := by
      rw [hsum, show (Finset.univ : Finset (ZMod 1)) = {0} by decide, Finset.sum_singleton]
    have hmass := fourth_short_mass (d := 1) (c := 0) hP (by linarith) (by decide) hl hn hfill
      (hQ _) fourthShortOne (by decide)
    norm_num at hl hu h₈ hmass
    have h := fourth_short_gap_one (a := 30 * a) (p := 30 * p) (v := 30 * v)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
    linarith only [hmass, h, hsum' (7 / 30), hsum' (7 / 30 - a), hm, hp]
  · obtain ⟨Q, hQ, hsum⟩ := Row4.exists_classMass hP.toIsProfile (d := 2)
    have hsum' (t : ℝ) : P t = Q 0 t + Q 1 t := by
      rw [hsum, show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
        Finset.sum_insert (by decide), Finset.sum_singleton]
    have heven := fourth_short_mass (d := 2) (c := 0) hP (by linarith) (by decide) hl hn hfill
      (hQ _) fourthShortEven (by decide)
    have hodd := fourth_short_mass (d := 2) (c := 1) hP (by linarith) (by decide) hl hn hfill
      (hQ _) fourthShortOdd (by decide)
    norm_num at hl hu h₈ heven hodd
    have h := fourth_short_gap_two (a := 30 * a) (p := 30 * p) (v := 30 * v)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    linarith only [heven, hodd, h, hsum' (7 / 30), hsum' (7 / 30 - a), hm, hp]

set_option maxHeartbeats 500000 in
/-- For the remaining minima the first and second bands are both full. -/
theorem fourth_profile_trim_short (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 1 / 10 ≤ a) (hu : a < 7 / 60) (hm : P (7 / 30) = 1 / 30)
    (hf : (4 / 30 - a) / 3 ≤ P (7 / 30 - a)) :
    P (1 / 9) - P (1 / 10) = 1 / 90 ∧ P (2 / 9) - P (1 / 5) = 1 / 45 := by
  obtain ⟨d, k, ρ, _, b, hd, hk, _, hb, hPb, hl, hr, _, _, hfill⟩ :=
    T3.prefixLevBlock hP (c := 7 / 30 - a) (by linarith) (by linarith)
  set p := P (7 / 30 - a) with hp
  set v := b - a with hdef
  have hv : v ≤ 7 / 30 - 2 * a := by linarith
  have hdk : d * k ≤ 3 := by
    by_contra! h
    have h₄ : (4 : ℝ) ≤ (d : ℝ) * k := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h₄ (show 0 ≤ p by linarith)]
  have hdiv : d ∣ 420 := by
    have := (Nat.le_mul_of_pos_right d hk).trans hdk
    interval_cases d <;> decide
  have hn : ∀ᶠ n : ℕ in U, (n : ZMod d) = 0 :=
    hS.mono fun n h => (ZMod.natCast_eq_zero_iff n d).mpr (hdiv.trans h.1)
  have hmiss (h : ℕ) (hh : 2 * k ≤ h) (hc : (h : ZMod d) * ρ = 0) :
      1 ≤ (h : ℝ) * a + 2 * (k : ℝ) * v - (k : ℝ) * (k + 1) * d * p ∨
        (h : ℝ) * a + (h - 2 * (k : ℝ)) * v + (k : ℝ) * (k + 1) * d * p ≤ 1 := by
    by_contra! hbad
    obtain ⟨n, hf, hmod, hnot⟩ :=
      ((hfill h hh 1 1 hbad.1 hbad.2).and (hn.and hP.omits)).exists
    exact hnot (hf n (hmod.trans hc.symm) (by simp) (by simp))
  have hk₃ := (Nat.le_mul_of_pos_left k hd).trans hdk
  rcases fourth_short_ninth (ρ := ρ) ha hf hdk hd hk hv hl
    (by simpa only [Nat.cast_ofNat] using hmiss 9 (by omega)) with
    ⟨rfl, rfl, ha', hp', hv'⟩ | ⟨rfl, rfl, hcase⟩
  · have hb' : b = 1 / 9 := by linarith
    rw [hb'] at hPb
    have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (1 / 10) ha
    refine ⟨by linarith, fourth_short_double hP ?_⟩
    intro L R hL hR
    filter_upwards [hfill 2 (by decide) L R (by norm_num; linarith) (by norm_num; linarith)]
      with n h
    exact fun z => h z (Subsingleton.elim _ _)
  · have he : (8 : ZMod d) * 1 = 0 := by
      rcases hcase with ⟨rfl, _⟩ | rfl <;> decide
    have h₈ := hmiss 8 (by decide) (by simpa only [Nat.cast_ofNat] using he)
    norm_num at hl hr h₈
    have hfills : FourthShortFill U S a p v d := by
      intro h hh L R hL hR
      apply hfill h (by omega) L R <;> norm_num <;> linarith
    exact (fourth_short_gaps hP ha hm hf hp hv hl (by linarith) hn hfills
      (by rcases h₈ with h | h <;> linarith) hcase).elim

end Erdos361.Reciprocal
