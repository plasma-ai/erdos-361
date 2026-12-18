module

public import Erdos361.UpperBound.Outer.Bands.ScalarRows
public import Erdos361.UpperBound.Outer.Bands.Statement
public import Erdos361.UpperBound.Outer.LowBands.Band6Join
import Erdos361.UpperBound.Outer.Bands.CandidateBounds
import Erdos361.UpperBound.Outer.CandidateBounds
import Erdos361.UpperBound.Outer.LowBands.Band6Exceptional
import Erdos361.UpperBound.Outer.LowBands.Band6Residual
import Erdos361.UpperBound.Outer.LowBands.PrimeBranch
import Erdos361.UpperBound.Outer.LowBands.Profile
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-! # Band six

Every cutoff `1/7 ≤ s ≤ 1/6` satisfies the semigroup upper bound. A standing profile whose
targets have gcd `g` with the period of the candidate splits by `g`:

* some `q ≤ 7` does not divide `g`: the targets miss `q` and `(q - 1) s ≤ 1`, so the candidate
  bounds the prefix (`semigroupPrefixCard_le_of_not_dvd`);
* `420` divides `g`: an excess over the candidate is an excess over `1/56` at the join `9/56`.
  The join cases leave a half-full fiber modulo a missing 11 or 13, which the base of the band
  or the ramp of that prime bounds, a half-full fiber modulo a missing 8, which `s/8` bounds,
  or the residual case (`band6_residual_le`). -/

@[expose] public section

open Filter

namespace Erdos361

open Shared Certificates.LowBandsDense

/-- The join of band six. -/
theorem bandJoin_six : bandJoin 6 = 9 / 56 := by
  unfold bandJoin bandBaseline
  norm_num

/-- The baseline of band six. -/
theorem bandBaseline_six : bandBaseline 6 = 1 / 56 := by
  unfold bandBaseline
  norm_num

/-- **Band six from its residual case.** The residual bound may use that the
sixfold top word misses the target in its actual quotient, as well as the
bound on the least scale and the half-fullness conditions. -/
theorem semigroupUpperOnBand_six_of_residualWordOmission
    (hres : ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
      StandingProfile U S P a → a ≤ 9 / 56 → (∀ᶠ n : ℕ in U, 420 ∣ n) →
      (∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) →
      (∀ᶠ n : ℕ in U, ∃ d, 44 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
        Support d 6 (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) ∧
        ¬ WordSum (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) 6 (n : ZMod d)) →
      (∀ d, 0 < d → d < 32 → ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) → ¬ d ∣ n →
        ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d
          ⌊(9 / 56 : ℝ) * n⌋₊ r).card ≤ leastPositive (S n) / d) →
      P (9 / 56) ≤ 1 / 56) :
    SemigroupUpperOnBand 6 := by
  intro s hs hs'
  have h7s : 1 / 7 ≤ s := by norm_num at hs ⊢; linarith
  have h6s : s ≤ 1 / 6 := by norm_num at hs' ⊢; linarith
  have hs0 : 0 < s := by linarith
  have hs2 : s ≤ 1 / 2 := by linarith
  refine semigroupUpperAt_of_profiles hs0 fun U S P a g hP hU ha0 has => ?_
  have hg : ∀ᶠ n : ℕ in U, n.gcd (constructionPeriod s) = g := hU.mono fun n h => h.1
  have hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) := hU.mono fun n h => h.2.1
  have hgn : ∀ᶠ n : ℕ in U, g ∣ n := hg.mono fun n h => h ▸ Nat.gcd_dvd_left n _
  have hcand : ∀ᶠ n : ℕ in U, lowCutoffCandidate s n = lowCutoffCandidate s g :=
    hg.mono fun n h => by rw [← lowCutoffCandidate_gcd s n, h]
  have hcut : 7 ≤ constructionCutoff s := by
    have hN : (1 : ℝ) ≤ (⌈64 / s⌉₊ : ℝ) := by exact_mod_cast Nat.one_le_ceil_iff.mpr (by positivity)
    have h64 : (7 : ℝ) ≤ 64 * (⌈64 / s⌉₊ : ℝ) / s := by
      rw [le_div_iff₀ hs0]
      linarith
    unfold constructionCutoff
    exact_mod_cast h64.trans (Nat.le_ceil _)
  -- A missing order up to 7 of `g` is missing from the targets.
  have hmissing (q : ℕ) (hq : 0 < q) (hq7 : q ≤ 7) (hqg : ¬ q ∣ g) : ∀ᶠ n : ℕ in U, ¬ q ∣ n :=
    (eventually_dvd_iff_of_gcd (Finset.dvd_lcm (f := id)
      (Finset.mem_Icc.mpr ⟨hq, hq7.trans hcut⟩)) hg).mono fun n h => h.not.mpr hqg
  by_cases h7 : ∀ q, 0 < q → q ≤ 7 → q ∣ g
  swap
  · -- Some `q ≤ 7` is missing: the candidate bounds the prefix.
    push Not at h7
    obtain ⟨q, hq, hq7, hqg⟩ := h7
    refine profile_le_of_eventually_card_le hP.toIsProfile (C := 1) ?_
    filter_upwards [hP.omits, hmissing q hq hq7 hqg, hcand] with n hn hqn hc
    rw [← hc]
    refine semigroupPrefixCard_le_of_not_dvd hs0 hs2 hq hqn ?_ hn
    have hqR : (q : ℝ) ≤ 7 := by exact_mod_cast hq7
    nlinarith
  -- `420` divides `g`: an excess is an excess at the join.
  have h420 : 420 ∣ g := by
    have h12 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 4 3)
      (h7 4 (by norm_num) (by norm_num)) (h7 3 (by norm_num) (by norm_num))
    have h60 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime (4 * 3) 5) h12
      (h7 5 (by norm_num) (by norm_num))
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime (4 * 3 * 5) 7)
      h60 (h7 7 (by norm_num) (by norm_num))
  have hn : ∀ᶠ n : ℕ in U, 420 ∣ n := hgn.mono fun n h => h420.trans h
  have hg0 : 0 < g := by
    obtain ⟨n, hgn', hn0⟩ := (hg.and (hP.le_atTop (eventually_gt_atTop 0))).exists
    rw [← hgn']
    exact Nat.gcd_pos_of_pos_left _ hn0
  by_contra! hlt
  have hbase := bandBase_le_lowCutoffCandidate (k := 6) (by norm_num) hs hs' hs2 g
  have hjoin := bandBaseline_lt_profile_join hP.toIsProfile 6 (hbase.trans_lt hlt)
  rw [bandJoin_six, bandBaseline_six] at hjoin
  rcases le_or_gt a (9 / 56) with ha | ha
  · rcases band6_join_cases hP ha hn hx with hle | ⟨p, hp, r, hfib⟩ | ⟨htop, hfib⟩
    · linarith
    · obtain ⟨n, hfn, hgn'⟩ := (hfib.and hgn).exists
      rcases hp with rfl | hp
      · -- At 8 the profile is at most `s/8`.
        have hexc := band6_eight_le hP has h7s h6s
          (hn.mono fun n h => dvd_trans (by norm_num) h) hfib
        have hcand' := div_le_lowCutoffCandidate hs0 hs2 hg0 (by norm_num : 0 < 8)
          fun h => hfn.2.2.1 (h.trans hgn')
        push_cast at hcand'
        linarith
      · have hpp : p.Prime := by rcases hp with rfl | rfl <;> norm_num
        have hcand' := primeRampScore_le_lowCutoffCandidate hs0 hs2 hpp
          fun h => hfn.2.2.1 (h.trans hgn')
        rcases band6_exceptional_le hP has h7s h6s hp hfib with hexc | hexc <;> linarith
    · have hle := hres hP ha hn hx htop hfib
      linarith
  · have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale (9 / 56)
      ha.le
    linarith

/-- Band six also follows from a residual bound stated using only the top support. -/
theorem semigroupUpperOnBand_six_of_residual
    (hres : ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
      StandingProfile U S P a → (∀ᶠ n : ℕ in U, 420 ∣ n) →
      (∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) →
      (∀ᶠ n : ℕ in U, ∃ d, 44 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
        Support d 6 (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊)) →
      (∀ d, 0 < d → d < 32 → ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) → ¬ d ∣ n →
        ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d
          ⌊(9 / 56 : ℝ) * n⌋₊ r).card ≤ leastPositive (S n) / d) →
      P (9 / 56) ≤ 1 / 56) :
    SemigroupUpperOnBand 6 := by
  refine semigroupUpperOnBand_six_of_residualWordOmission ?_
  intro U S P a hP _ hn hx htop hfib
  exact hres hP hn hx (htop.mono fun _ ⟨d, h44, hdx, hdn, hS, _⟩ => ⟨d, h44, hdx, hdn, hS⟩) hfib

/-- **Band six.** The semigroup upper bound holds for cutoffs between `1/7` and `1/6`. -/
theorem semigroupUpperOnBand_six : SemigroupUpperOnBand 6 :=
  semigroupUpperOnBand_six_of_residualWordOmission fun hP _ hn hx htop hfib =>
    band6_residual_le hP hn hx htop hfib

end Erdos361
