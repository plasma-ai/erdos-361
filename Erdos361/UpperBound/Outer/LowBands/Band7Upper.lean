module

public import Erdos361.UpperBound.Outer.Bands.Statement
public import Erdos361.UpperBound.Outer.LowBands.Band7Join
import Erdos361.UpperBound.Outer.Bands.CandidateBounds
import Erdos361.UpperBound.Outer.Bands.CoupledRows
import Erdos361.UpperBound.Outer.CandidateBounds
import Erdos361.UpperBound.Outer.LowBands.Band7Donor
import Erdos361.UpperBound.Outer.LowBands.Band7Exceptional
import Erdos361.UpperBound.Outer.LowBands.Band7Residual
import Erdos361.UpperBound.Outer.LowBands.JoinTrim
import Erdos361.UpperBound.Outer.LowBands.Physical
import Erdos361.UpperBound.Outer.LowBands.PrimeBranch
import Erdos361.UpperBound.Outer.LowBands.Profile
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-! # Band seven

Every cutoff `1/8 ≤ s ≤ 1/7` satisfies the semigroup upper bound. A standing profile whose
targets have gcd `g` with the period of the candidate splits by `g`:

* some `q ≤ 8` does not divide `g`: the targets miss `q` and `(q - 1) s ≤ 1`, so the candidate
  bounds the prefix (`semigroupPrefixCard_le_of_not_dvd`);
* `840` divides `g`: an excess over the candidate is an excess over `1/72` at the join `5/36`.
  The join cases leave a half-full fiber modulo a missing 11 or 13, which the ramp of that
  prime bounds, a half-full fiber modulo a missing 9, which `s/9` bounds, or the residual case
  (`band7_residual_le`).

In the residual case the top orders either stay below a bound along the ultrafilter or
diverge. A bounded top takes the residual cover up to the trim `1/12` and the join trim above
it. A diverging top takes the residual cover up to `7/108`, the join trim above `1/12`, and the
top cap with the donor window in between (`band7_donor_le`). -/

@[expose] public section

open Filter

namespace Erdos361

open Shared Certificates.LowBandsDense

/-- **Residual case of band seven.** On targets divisible by `840`, if the row of 7 copies at
the join `5/36` has a top quotient of order at least 44 and no fiber over a missing order below
32 dividing the least positive member is more than half full, the profile at the join is at
most `1/72`. -/
theorem band7_residual_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hn : ∀ᶠ n : ℕ in U, 840 ∣ n)
    (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (htop : ∀ᶠ n : ℕ in U, ∃ d, 44 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      Support d 7 (rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊))
    (hfib : ∀ d, 0 < d → d < 32 → ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) → ¬ d ∣ n →
      ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d
        ⌊(5 / 36 : ℝ) * n⌋₊ r).card ≤ leastPositive (S n) / d) :
    P (5 / 36) ≤ 1 / 72 := by
  have hfibs : ∀ᶠ n : ℕ in U, ∀ d ∈ Finset.range 32, 0 < d → d ∣ leastPositive (S n) →
      ¬ d ∣ n → ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d
        ⌊(5 / 36 : ℝ) * n⌋₊ r).card ≤ leastPositive (S n) / d := by
    refine (eventually_all_finset _).mpr fun d hd => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · exact Eventually.of_forall fun n h => absurd h (lt_irrefl 0)
    · exact (hfib d hd0 (Finset.mem_range.mp hd)).mono fun n h _ => h
  have hjoin : 0 ≤ bandJoin 7 := by rw [bandJoin_seven]; norm_num
  -- A top witness bounds the prefix by the residual cover up to `7/108` when its order is at
  -- least `D`, up to `1/12` when it is below `D`, and by the join trim above `1/12`.
  have hper (D : ℕ) (hD : 1 ≤ D) : ∀ᶠ n : ℕ in U, (∃ d, 44 ≤ d ∧ d ∣ leastPositive (S n) ∧
      ¬ d ∣ n ∧ Support d 7 (rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊) ∧
      (D ≤ d ∧ (leastPositive (S n) : ℝ) / n ≤ 7 / 108 ∨ d < D ∨
        1 / 12 < (leastPositive (S n) : ℝ) / n)) →
      (semigroupPrefixCard (S n) ⌊bandJoin 7 * n⌋₊ : ℝ) ≤
        n * (bandBaseline 7 + bandJoin 7 / D) + (D + 2) := by
    filter_upwards [hP.omits, hP.le_atTop (eventually_gt_atTop 0), hn, hx, hfibs]
      with n hmiss hn0 hdiv hx0 hfibn ⟨d, hd, hdx, hdn, hsupp, hcase⟩
    set x := leastPositive (S n)
    have hxS : x ∈ S n := leastPositive_mem hx0
    have hmin (y : ℕ) (hy : y ∈ S n) (hy0 : 0 < y) : x ≤ y := Nat.sInf_le ⟨hy0, hy⟩
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have herr : 0 ≤ (n : ℝ) * (bandJoin 7 / D) := by positivity
    rw [mul_add]
    rcases le_or_gt ((x : ℝ) / n) (1 / 12) with hA | hA
    · have hres : D ≤ d ∧ (x : ℝ) / n ≤ 7 / 108 ∨ d < D ∧ (x : ℝ) / n ≤ 1 / 12 := by
        rcases hcase with h | h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, hA⟩
        · exact absurd h (not_lt.mpr hA)
      have hsparse := sparsePhases_of_fibers (n := n) (E := ⌊bandJoin 7 * n⌋₊) (J := 32) hx0 hxS
        fun q hq hq32 hqx hqn r => by
          rw [bandJoin_seven]
          exact hfibn q (Finset.mem_range.mpr hq32) hq hqx hqn r
      have htop' : 7 * ((projectedBandRow (S n) x ⌊bandJoin 7 * n⌋₊ d).card - 1) + 2 ≤ d := by
        rw [projectedBandRow_eq_image, image_cast_rowResidues hdx, bandJoin_seven]
        exact hsupp.card
      have h := semigroupPrefixCard_le_band7Residual hn0 hx0 hxS hmin hmiss hD hdiv hsparse hd
        hdx hdn htop' hres
      linarith
    · have h := semigroupPrefixCard_le_joinTrim (k := 7) (by norm_num) hmiss
        (fun i hi hi4 => dvd_trans (by
          have : i < 4 := by omega
          interval_cases i <;> norm_num) hdiv)
        (fun y hy hy0 => by
          have hxy : (x : ℝ) ≤ y := by exact_mod_cast hmin y hy hy0
          rw [lt_div_iff₀ hnR] at hA
          rw [bandJoin_seven, bandBaseline_seven]
          norm_num
          linarith)
      linarith
  -- Witnesses for every large `D` bound the profile at the join by the baseline.
  have hfinish (D₁ : ℕ) (hb : ∀ D : ℕ, D₁ ≤ D → ∀ᶠ n : ℕ in U, ∃ d, 44 ≤ d ∧
      d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧ Support d 7 (rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊) ∧
      (D ≤ d ∧ (leastPositive (S n) : ℝ) / n ≤ 7 / 108 ∨ d < D ∨
        1 / 12 < (leastPositive (S n) : ℝ) / n)) : P (5 / 36) ≤ 1 / 72 := by
    rw [← bandJoin_seven, ← bandBaseline_seven]
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨D, hD⟩ := exists_nat_gt (max (bandJoin 7 / ε) D₁)
    have hDR : (0 : ℝ) < D :=
      ((div_nonneg hjoin hε.le).trans (le_max_left _ _)).trans_lt hD
    have hD1 : 1 ≤ D := by exact_mod_cast hDR
    have hDD : D₁ ≤ D := by exact_mod_cast ((le_max_right _ _).trans hD.le)
    have hsmall : bandJoin 7 / D < ε := by
      have h := (le_max_left _ _).trans_lt hD
      rw [div_lt_iff₀ hε] at h
      rw [div_lt_iff₀ hDR]
      linarith
    have hlim : P (bandJoin 7) ≤ bandBaseline 7 + bandJoin 7 / D :=
      profile_le_of_eventually_card_le hP.toIsProfile
        (((hb D hDD).and (hper D hD1)).mono fun n h => h.2 h.1)
    linarith
  by_cases hdiv : ∀ D : ℕ, ∀ᶠ n : ℕ in U, ∃ d, D ≤ d ∧ 44 ≤ d ∧ d ∣ leastPositive (S n) ∧
      ¬ d ∣ n ∧ Support d 7 (rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊)
  · -- The top orders diverge.
    rcases lt_or_ge a (7 / 108) with ha | ha
    · refine hfinish 0 fun D _ => ?_
      filter_upwards [hdiv D, hP.scale.eventually (gt_mem_nhds ha)]
        with n ⟨d, hdD, hd, hdx, hdn, hsupp⟩ hA
      exact ⟨d, hd, hdx, hdn, hsupp, Or.inl ⟨hdD, hA.le⟩⟩
    rcases le_or_gt a (1 / 12) with ha' | ha'
    · have hcap := profile_le_add_of_topCap hP (k := 7) (by norm_num) (by linarith : a < 5 / 36)
        hx fun D => (hdiv D).mono fun n ⟨d, hdD, _, hdx, _, hsupp⟩ => ⟨d, hdD, hdx, hsupp.card⟩
      rw [Nat.cast_ofNat] at hcap
      exact band7_donor_le hP ha ha' hcap
    · refine hfinish 0 fun D _ => ?_
      filter_upwards [htop, hP.scale.eventually (lt_mem_nhds ha')]
        with n ⟨d, hd, hdx, hdn, hsupp⟩ hA
      exact ⟨d, hd, hdx, hdn, hsupp, Or.inr (Or.inr hA)⟩
  · -- The top orders stay below some `D₀`.
    simp only [not_forall] at hdiv
    obtain ⟨D₀, hD₀⟩ := hdiv
    refine hfinish D₀ fun D hDD => ?_
    filter_upwards [htop, Ultrafilter.eventually_not.mpr hD₀]
      with n ⟨d, hd, hdx, hdn, hsupp⟩ hbd
    have hdD : d < D₀ := not_le.mp fun h => hbd ⟨d, h, hd, hdx, hdn, hsupp⟩
    exact ⟨d, hd, hdx, hdn, hsupp, Or.inr (Or.inl (hdD.trans_le hDD))⟩

/-- **Band seven.** Every cutoff `1/8 ≤ s ≤ 1/7` satisfies the semigroup upper bound. -/
theorem semigroupUpperOnBand_seven : SemigroupUpperOnBand 7 := by
  intro s hs hs'
  have h8s : 1 / 8 ≤ s := by norm_num at hs ⊢; linarith
  have h7s : s ≤ 1 / 7 := by norm_num at hs' ⊢; linarith
  have hs0 : 0 < s := by linarith
  have hs2 : s ≤ 1 / 2 := by linarith
  refine semigroupUpperAt_of_profiles hs0 fun U S P a g hP hU ha0 has => ?_
  have hg : ∀ᶠ n : ℕ in U, n.gcd (constructionPeriod s) = g := hU.mono fun n h => h.1
  have hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) := hU.mono fun n h => h.2.1
  have hgn : ∀ᶠ n : ℕ in U, g ∣ n := hg.mono fun n h => h ▸ Nat.gcd_dvd_left n _
  have hcand : ∀ᶠ n : ℕ in U, lowCutoffCandidate s n = lowCutoffCandidate s g :=
    hg.mono fun n h => by rw [← lowCutoffCandidate_gcd s n, h]
  have hcut : 8 ≤ constructionCutoff s := by
    have hN : (1 : ℝ) ≤ (⌈64 / s⌉₊ : ℝ) := by exact_mod_cast Nat.one_le_ceil_iff.mpr (by positivity)
    have h64 : (8 : ℝ) ≤ 64 * (⌈64 / s⌉₊ : ℝ) / s := by
      rw [le_div_iff₀ hs0]
      linarith
    unfold constructionCutoff
    exact_mod_cast h64.trans (Nat.le_ceil _)
  -- A missing order up to 8 of `g` is missing from the targets.
  have hmissing (q : ℕ) (hq : 0 < q) (hq8 : q ≤ 8) (hqg : ¬ q ∣ g) : ∀ᶠ n : ℕ in U, ¬ q ∣ n :=
    (eventually_dvd_iff_of_gcd (Finset.dvd_lcm (f := id)
      (Finset.mem_Icc.mpr ⟨hq, hq8.trans hcut⟩)) hg).mono fun n h => h.not.mpr hqg
  by_cases h8 : ∀ q, 0 < q → q ≤ 8 → q ∣ g
  swap
  · -- Some `q ≤ 8` is missing: the candidate bounds the prefix.
    push Not at h8
    obtain ⟨q, hq, hq8, hqg⟩ := h8
    refine profile_le_of_eventually_card_le hP.toIsProfile (C := 1) ?_
    filter_upwards [hP.omits, hmissing q hq hq8 hqg, hcand] with n hn hqn hc
    rw [← hc]
    refine semigroupPrefixCard_le_of_not_dvd hs0 hs2 hq hqn ?_ hn
    have hqR : (q : ℝ) ≤ 8 := by exact_mod_cast hq8
    nlinarith
  -- `840` divides `g`: an excess is an excess at the join.
  have h840 : 840 ∣ g := by
    have h24 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 8 3)
      (h8 8 (by norm_num) (by norm_num)) (h8 3 (by norm_num) (by norm_num))
    have h120 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (8 * 3) 5) h24
      (h8 5 (by norm_num) (by norm_num))
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (8 * 3 * 5) 7)
      h120 (h8 7 (by norm_num) (by norm_num))
  have hn : ∀ᶠ n : ℕ in U, 840 ∣ n := hgn.mono fun n h => h840.trans h
  have hg0 : 0 < g := by
    obtain ⟨n, hgn', hn0⟩ := (hg.and (hP.le_atTop (eventually_gt_atTop 0))).exists
    rw [← hgn']
    exact Nat.gcd_pos_of_pos_left _ hn0
  by_contra! hlt
  have hbase := bandBase_le_lowCutoffCandidate (k := 7) (by norm_num) hs hs' hs2 g
  have hjoin := bandBaseline_lt_profile_join hP.toIsProfile 7 (hbase.trans_lt hlt)
  rw [bandJoin_seven, bandBaseline_seven] at hjoin
  rcases le_or_gt a (5 / 36) with ha | ha
  · rcases band7_join_cases hP ha hn hx with hle | ⟨p, hp, r, hfib⟩ | ⟨htop, hfib⟩
    · linarith
    · obtain ⟨n, hfn, hgn'⟩ := (hfib.and hgn).exists
      rcases hp with rfl | hp
      · -- At 9 the profile is at most `s/9`.
        have hexc := band7_nine_le hP has h8s h7s
          (hn.mono fun n h => dvd_trans (by norm_num) h) hfib
        have hcand' := div_le_lowCutoffCandidate hs0 hs2 hg0 (by norm_num : 0 < 9)
          fun h => hfn.2.2.1 (h.trans hgn')
        push_cast at hcand'
        linarith
      · have hexc := band7_exceptional_le hP has h8s h7s hp hfib
        have hpp : p.Prime := by rcases hp with rfl | rfl <;> norm_num
        have hcand' := primeRampScore_le_lowCutoffCandidate hs0 hs2 hpp
          fun h => hfn.2.2.1 (h.trans hgn')
        linarith
    · have hle := band7_residual_le hP hn hx
        (htop.mono fun n ⟨d, h1, h2, h3, h4, _⟩ => ⟨d, h1, h2, h3, h4⟩) hfib
      linarith
  · have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale (5 / 36)
      ha.le
    linarith

end Erdos361
