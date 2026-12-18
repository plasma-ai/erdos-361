module

public import Erdos361.UpperBound.Outer.Bands.Statement
public import Erdos361.UpperBound.Outer.LowBands.Band9Join
import Erdos361.UpperBound.Outer.Bands.CandidateBounds
import Erdos361.UpperBound.Outer.Bands.CoupledRows
import Erdos361.UpperBound.Outer.CandidateBounds
import Erdos361.UpperBound.Outer.LowBands.Band9Residual
import Erdos361.UpperBound.Outer.LowBands.JoinTrim
import Erdos361.UpperBound.Outer.LowBands.Physical
import Erdos361.UpperBound.Outer.LowBands.PrimeBranch
import Erdos361.UpperBound.Outer.LowBands.Profile
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-! # Band nine

Every cutoff `1/10 ≤ s ≤ 1/9` satisfies the semigroup upper bound. A standing profile whose
targets have gcd `g` with the period of the candidate splits by `g`:

* some `q ≤ 10` does not divide `g`: the targets miss `q` and `(q - 1) s ≤ 1`, so the candidate
  bounds the prefix (`semigroupPrefixCard_le_of_not_dvd`);
* `2520` divides `g` but `11` does not: the prime branch at `q = 11` bounds the prefix by
  `s/11` and the first two terms of the ramp of 11, both at most the candidate;
* `27720` divides `g`: an excess over the candidate is an excess over `1/110` at the join
  `6/55`. The join cases leave a half-full fiber modulo a missing 13 or 17, which the ramp of
  that prime bounds, or the residual case, where the residual cover up to the trim `7/110` and
  the join trim above it bound the profile at the join by `1/110` (`band9_residual_le`). -/

@[expose] public section

open Filter

namespace Erdos361

open Shared Certificates.LowBandsDense

/-- **Residual case of band nine.** On targets divisible by `27720`, if the row of 9 copies at
the join `6/55` has a top quotient of order at least 40 and no fiber over a missing order below
30 dividing the least positive member is more than half full, the profile at the join is at
most `1/110`. Up to the trim `7/110` the residual cover bounds the prefix by
`n/110 + n u/D + D + 1` for every `D ≥ 1`; above it the join trim bounds it by `n/110 + 2`. -/
theorem band9_residual_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hn : ∀ᶠ n : ℕ in U, 27720 ∣ n)
    (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (htop : ∀ᶠ n : ℕ in U, ∃ d, 40 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      Support d 9 (rowResidues (S n) d ⌊(6 / 55 : ℝ) * n⌋₊))
    (hfib : ∀ d, 0 < d → d < 30 → ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) → ¬ d ∣ n →
      ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d
        ⌊(6 / 55 : ℝ) * n⌋₊ r).card ≤ leastPositive (S n) / d) :
    P (6 / 55) ≤ 1 / 110 := by
  have hfibs : ∀ᶠ n : ℕ in U, ∀ d ∈ Finset.range 30, 0 < d → d ∣ leastPositive (S n) →
      ¬ d ∣ n → ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d
        ⌊(6 / 55 : ℝ) * n⌋₊ r).card ≤ leastPositive (S n) / d := by
    refine (eventually_all_finset _).mpr fun d hd => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · exact Eventually.of_forall fun n h => absurd h (lt_irrefl 0)
    · exact (hfib d hd0 (Finset.mem_range.mp hd)).mono fun n h _ => h
  have hjoin : 0 ≤ bandJoin 9 := by rw [bandJoin_nine]; norm_num
  have hbound (D : ℕ) (hD : 1 ≤ D) : ∀ᶠ n : ℕ in U,
      (semigroupPrefixCard (S n) ⌊bandJoin 9 * n⌋₊ : ℝ) ≤
        n * (bandBaseline 9 + bandJoin 9 / D) + (D + 2) := by
    filter_upwards [hP.omits, hP.le_atTop (eventually_gt_atTop 0), hn, hx, htop, hfibs]
      with n hmiss hn0 hdiv hx0 ⟨d, hd, hdx, hdn, hsupp⟩ hfibn
    set x := leastPositive (S n)
    have hxS : x ∈ S n := leastPositive_mem hx0
    have hmin (y : ℕ) (hy : y ∈ S n) (hy0 : 0 < y) : x ≤ y := Nat.sInf_le ⟨hy0, hy⟩
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have herr : 0 ≤ (n : ℝ) * (bandJoin 9 / D) := by positivity
    rw [mul_add]
    rcases le_or_gt ((x : ℝ) / n) (7 / 110) with hA | hA
    · have hsparse := sparsePhases_of_fibers (n := n) (E := ⌊bandJoin 9 * n⌋₊) (J := 30) hx0 hxS
        fun q hq hq30 hqx hqn r => by
          rw [bandJoin_nine]
          exact hfibn q (Finset.mem_range.mpr hq30) hq hqx hqn r
      have htop' : 9 * ((projectedBandRow (S n) x ⌊bandJoin 9 * n⌋₊ d).card - 1) + 2 ≤ d := by
        rw [projectedBandRow_eq_image, image_cast_rowResidues hdx, bandJoin_nine]
        exact hsupp.card
      have h := semigroupPrefixCard_le_band9Residual hn0 hx0 hxS hmin hmiss hD hdiv hsparse hA hd
        hdx hdn htop'
      linarith
    · have h := semigroupPrefixCard_le_joinTrim (k := 9) (by norm_num) hmiss
        (fun i hi hi5 => dvd_trans (by
          have : i < 5 := by omega
          interval_cases i <;> norm_num) hdiv)
        (fun y hy hy0 => by
          have hxy : (x : ℝ) ≤ y := by exact_mod_cast hmin y hy hy0
          rw [lt_div_iff₀ hnR] at hA
          rw [bandJoin_nine, bandBaseline_nine]
          norm_num
          linarith)
      linarith
  have hlim (D : ℕ) (hD : 1 ≤ D) : P (bandJoin 9) ≤ bandBaseline 9 + bandJoin 9 / D :=
    profile_le_of_eventually_card_le hP.toIsProfile (hbound D hD)
  rw [← bandJoin_nine, ← bandBaseline_nine]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨D, hD⟩ := exists_nat_gt (bandJoin 9 / ε)
  have hDR : (0 : ℝ) < D := (div_nonneg hjoin hε.le).trans_lt hD
  have hD1 : 1 ≤ D := by exact_mod_cast hDR
  have hsmall : bandJoin 9 / D < ε := by
    rw [div_lt_iff₀ hε] at hD
    rw [div_lt_iff₀ hDR]
    linarith
  linarith [hlim D hD1]

/-- **Band nine.** Every cutoff `1/10 ≤ s ≤ 1/9` satisfies the semigroup upper bound. -/
theorem semigroupUpperOnBand_nine : SemigroupUpperOnBand 9 := by
  intro s hs hs'
  have h10s : 1 / 10 ≤ s := by norm_num at hs ⊢; linarith
  have h9s : s ≤ 1 / 9 := by norm_num at hs' ⊢; linarith
  have hs0 : 0 < s := by linarith
  have hs2 : s ≤ 1 / 2 := by linarith
  refine semigroupUpperAt_of_profiles hs0 fun U S P a g hP hU ha0 has => ?_
  have hg : ∀ᶠ n : ℕ in U, n.gcd (constructionPeriod s) = g := hU.mono fun n h => h.1
  have hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) := hU.mono fun n h => h.2.1
  have hgn : ∀ᶠ n : ℕ in U, g ∣ n := hg.mono fun n h => h ▸ Nat.gcd_dvd_left n _
  have hg0 : 0 < g := by
    obtain ⟨n, hn⟩ := hg.exists
    exact hn ▸ Nat.gcd_pos_of_pos_right n (constructionPeriod_pos s)
  have hcand : ∀ᶠ n : ℕ in U, lowCutoffCandidate s n = lowCutoffCandidate s g :=
    hg.mono fun n h => by rw [← lowCutoffCandidate_gcd s n, h]
  have hcut : 11 ≤ constructionCutoff s := by
    have hN : (1 : ℝ) ≤ (⌈64 / s⌉₊ : ℝ) := by exact_mod_cast Nat.one_le_ceil_iff.mpr (by positivity)
    have h64 : (11 : ℝ) ≤ 64 * (⌈64 / s⌉₊ : ℝ) / s := by
      rw [le_div_iff₀ hs0]
      linarith
    unfold constructionCutoff
    exact_mod_cast h64.trans (Nat.le_ceil _)
  -- A missing order up to 11 of `g` is missing from the targets.
  have hmissing (q : ℕ) (hq : 0 < q) (hq11 : q ≤ 11) (hqg : ¬ q ∣ g) : ∀ᶠ n : ℕ in U, ¬ q ∣ n :=
    (eventually_dvd_iff_of_gcd (Finset.dvd_lcm (f := id)
      (Finset.mem_Icc.mpr ⟨hq, hq11.trans hcut⟩)) hg).mono fun n h => h.not.mpr hqg
  by_cases h10 : ∀ q, 0 < q → q ≤ 10 → q ∣ g
  swap
  · -- Some `q ≤ 10` is missing: the candidate bounds the prefix.
    push Not at h10
    obtain ⟨q, hq, hq10, hqg⟩ := h10
    refine profile_le_of_eventually_card_le hP.toIsProfile (C := 1) ?_
    filter_upwards [hP.omits, hmissing q hq (by omega) hqg, hcand] with n hn hqn hc
    rw [← hc]
    refine semigroupPrefixCard_le_of_not_dvd hs0 hs2 hq hqn ?_ hn
    have hqR : (q : ℝ) ≤ 10 := by exact_mod_cast hq10
    nlinarith
  by_cases h11 : 11 ∣ g
  swap
  · -- `2520` divides `g` and 11 does not: the prime branch at 11.
    have hramp : (s + (s - 1 / 10)) / 11 ≤ primeRampScore 11 s := by
      have h := two_terms_le_primeRampScore (d := 11) (by norm_num) hs0.le
      have e : (((11 - 1 : ℕ)) : ℝ) = 10 := by norm_num
      simp only [e, Nat.cast_ofNat] at h
      rwa [max_eq_right (by linarith)] at h
    have hmax : max (s / ((11 : ℕ) : ℝ)) ((2 * s - 1 / (((9 : ℕ) : ℝ) + 1)) /
        (((9 : ℕ) : ℝ) + 2)) ≤ lowCutoffCandidate s g := by
      refine max_le (div_le_lowCutoffCandidate hs0 hs2 hg0 (by norm_num) h11) ?_
      refine le_trans (le_of_eq ?_) (hramp.trans
        (primeRampScore_le_lowCutoffCandidate hs0 hs2 (by norm_num) h11))
      push_cast
      ring
    refine profile_le_of_eventually_card_le hP.toIsProfile (C := 2) ?_
    filter_upwards [hP.omits, hgn] with n hn hgn'
    have h := semigroupPrefixCard_le_primeBranch (k := 9) (q := 11) (by norm_num) hs hs'
      (by norm_num) (fun d hd hd11 => (h10 d hd (by omega)).trans hgn') hn
    exact h.trans (by gcongr)
  -- `27720` divides `g`: an excess is an excess at the join.
  have h27720 : 27720 ∣ g := by
    have h72 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 8 9)
      (h10 8 (by norm_num) (by norm_num)) (h10 9 (by norm_num) (by norm_num))
    have h360 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (8 * 9) 5) h72
      (h10 5 (by norm_num) (by norm_num))
    have h2520 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (8 * 9 * 5) 7)
      h360 (h10 7 (by norm_num) (by norm_num))
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (8 * 9 * 5 * 7) 11)
      h2520 h11
  have hn : ∀ᶠ n : ℕ in U, 27720 ∣ n := hgn.mono fun n h => h27720.trans h
  by_contra! hlt
  have hbase := bandBase_le_lowCutoffCandidate (k := 9) (by norm_num) hs hs' hs2 g
  have hjoin := bandBaseline_lt_profile_join hP.toIsProfile 9 (hbase.trans_lt hlt)
  rw [bandJoin_nine, bandBaseline_nine] at hjoin
  rcases le_or_gt a (6 / 55) with ha | ha
  · rcases band9_join_cases hP ha hn hx with hle | ⟨p, hp, r, hfib⟩ | ⟨htop, hfib⟩
    · linarith
    · have hexc := band9_exceptional_le hP has h10s h9s hp hfib
      obtain ⟨n, hfn, hgn'⟩ := (hfib.and hgn).exists
      have hpp : p.Prime := by rcases hp with rfl | rfl <;> norm_num
      have hcand' := primeRampScore_le_lowCutoffCandidate hs0 hs2 hpp
        fun h => hfn.2.2.1 (h.trans hgn')
      linarith
    · have hle := band9_residual_le hP hn hx
        (htop.mono fun n ⟨d, h1, h2, h3, h4, _⟩ => ⟨d, h1, h2, h3, h4⟩) hfib
      linarith
  · have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale (6 / 55)
      ha.le
    linarith

end Erdos361
