module

public import Erdos361.UpperBound.Outer.Bands.Statement
public import Erdos361.UpperBound.Outer.LowBands.Profile
import Erdos361.UpperBound.Anchors.A9.Anchor
import Erdos361.UpperBound.Outer.Bands.CandidateBounds
import Erdos361.UpperBound.Outer.CandidateBounds
import Erdos361.UpperBound.Outer.LowBands.Candidate
import Erdos361.UpperBound.Outer.LowBands.PrimeBranch
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-! # The upper bound on band five from its join and exceptional primes -/

@[expose] public section

open Filter

namespace Erdos361

open Shared

/-- The join has excess only in the presence of a half-full fiber at a missing special prime. -/
def BandFiveJoinBound : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → a ≤ 4 / 21 → (∀ᶠ n : ℕ in U, 420 ∣ n) →
    (∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) →
    P (4 / 21) ≤ 1 / 42 ∨ ∃ p, (p = 11 ∨ p = 13) ∧ ∃ r : ZMod p,
      ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧
        leastPositive (S n) / p <
          2 * (windowFiber (S n) (leastPositive (S n)) p ⌊(4 / 21 : ℝ) * n⌋₊ r).card

/-- The exceptional prime at the join controls the profile at the requested cutoff. -/
def BandFivePrimeBound : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ} {p : ℕ} {r : ZMod p},
    StandingProfile U S P a → a ≤ s → a ≤ 4 / 21 → 1 / 6 ≤ s → s ≤ 1 / 5 →
    (∀ᶠ n : ℕ in U, 420 ∣ n) → (p = 11 ∨ p = 13) → bandBase 5 s < P s →
    1 / 42 < P (4 / 21) →
    (∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧
      leastPositive (S n) / p <
        2 * (windowFiber (S n) (leastPositive (S n)) p ⌊(4 / 21 : ℝ) * n⌋₊ r).card) →
    P s ≤ max (bandBase 5 s) (primeRampScore p s)

/-- The join dichotomy and prime transport give the upper bound throughout `[1/6, 1/5]`. -/
theorem semigroupUpperOnBand_five_of_join_and_prime (hjoinBound : BandFiveJoinBound)
    (hprimeBound : BandFivePrimeBound) : SemigroupUpperOnBand 5 := by
  intro s hs hs'
  have h6s : 1 / 6 ≤ s := by norm_num at hs ⊢; linarith
  have h5s : s ≤ 1 / 5 := by norm_num at hs' ⊢; linarith
  have hs0 : 0 < s := by linarith
  have hs2 : s ≤ 1 / 2 := by linarith
  refine semigroupUpperAt_of_profiles hs0 fun U S P a g hP hU ha0 has => ?_
  have hg : ∀ᶠ n : ℕ in U, n.gcd (constructionPeriod s) = g := hU.mono fun _ h => h.1
  have hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) := hU.mono fun _ h => h.2.1
  have hgn : ∀ᶠ n : ℕ in U, g ∣ n := hg.mono fun n h => h ▸ Nat.gcd_dvd_left n _
  have hcand : ∀ᶠ n : ℕ in U, lowCutoffCandidate s n = lowCutoffCandidate s g :=
    hg.mono fun n h => by rw [← lowCutoffCandidate_gcd s n, h]
  have hcut : 6 ≤ constructionCutoff s := by
    have hN : (1 : ℝ) ≤ (⌈64 / s⌉₊ : ℝ) := by
      exact_mod_cast Nat.one_le_ceil_iff.mpr (by positivity : 0 < 64 / s)
    have hbound : (6 : ℝ) ≤ 64 * (⌈64 / s⌉₊ : ℝ) / s := by
      rw [le_div_iff₀ hs0]
      linarith
    unfold constructionCutoff
    exact_mod_cast hbound.trans (Nat.le_ceil _)
  by_cases h6 : ∀ q, 0 < q → q ≤ 6 → q ∣ g
  swap
  · push Not at h6
    obtain ⟨q, hq, hq6, hqg⟩ := h6
    have hmissing : ∀ᶠ n : ℕ in U, ¬ q ∣ n :=
      (eventually_dvd_iff_of_gcd (Finset.dvd_lcm (f := id)
        (Finset.mem_Icc.mpr ⟨hq, hq6.trans hcut⟩)) hg).mono fun _ h => h.not.mpr hqg
    refine profile_le_of_eventually_card_le hP.toIsProfile (C := 1) ?_
    filter_upwards [hP.omits, hmissing, hcand] with n hn hqn hc
    rw [← hc]
    refine semigroupPrefixCard_le_of_not_dvd hs0 hs2 hq hqn ?_ hn
    have hqR : (q : ℝ) ≤ 6 := by exact_mod_cast hq6
    nlinarith
  have h12 : 12 ∣ g := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 4 3)
    (h6 4 (by norm_num) (by norm_num)) (h6 3 (by norm_num) (by norm_num))
  have h60 : 60 ∣ g := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 12 5)
    h12 (h6 5 (by norm_num) (by norm_num))
  by_cases h7 : 7 ∣ g
  swap
  · have h60n : ∀ᶠ n : ℕ in U, 60 ∣ n := hgn.mono fun n h => h60.trans h
    have hA9 := (anchorA9 h6s (h5s.trans (by norm_num))).profile_le hP (h60n.and hx) ha0 has
    exact hA9.trans (bandFiveSevenWeight_le_lowCutoffCandidate h6s h5s h7)
  have h420 : 420 ∣ g := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 60 7) h60 h7
  have hn : ∀ᶠ n : ℕ in U, 420 ∣ n := hgn.mono fun n h => h420.trans h
  by_contra! hexcess
  have hbase := bandBase_le_lowCutoffCandidate (k := 5) (by norm_num) hs hs' hs2 g
  have hprofile := hbase.trans_lt hexcess
  have hjoin := bandBaseline_lt_profile_join hP.toIsProfile 5 hprofile
  have hj : bandJoin 5 = 4 / 21 := by norm_num [bandJoin, bandBaseline]
  have hb : bandBaseline 5 = 1 / 42 := by norm_num [bandBaseline]
  rw [hj, hb] at hjoin
  rcases le_or_gt a (4 / 21) with ha | ha
  · rcases hjoinBound hP ha hn hx with hle | ⟨p, hp, r, hfiber⟩
    · linarith
    · obtain ⟨n, hfn, hgn'⟩ := (hfiber.and hgn).exists
      have hpp : p.Prime := by rcases hp with rfl | rfl <;> norm_num
      have hramp := primeRampScore_le_lowCutoffCandidate hs0 hs2 hpp
        fun h => hfn.2.2.1 (h.trans hgn')
      have hle := hprimeBound hP has ha h6s h5s hn hp hprofile hjoin hfiber
      exact hexcess.not_ge (hle.trans (max_le hbase hramp))
  · have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale (4 / 21) ha.le
    linarith

end Erdos361
