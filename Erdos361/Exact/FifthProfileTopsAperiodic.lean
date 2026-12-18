module

public import Erdos361.Exact.FifthProfileData
public import Erdos361.UpperBound.Outer.LowBands.Band5Join
import Erdos361.Exact.FifthProfileTopsAperiodicMass
import Erdos361.Exact.FifthProfileTopsAperiodicPre
import Erdos361.Exact.FifthProfileTopsAperiodicOnset
import Erdos361.Exact.FifthProfileTopsSaturated
import Erdos361.UpperBound.Outer.LowBands.Band5Aperiodic
import Erdos361.UpperBound.Outer.LowBands.Band5Preliminary
import Erdos361.UpperBound.Outer.LowBands.Band5PreliminaryIndividual
import Erdos361.UpperBound.Shared.Triples
import Erdos361.Certificates.LowBandsDense.Band5ScanThrough27
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The aperiodic shifted comparison at the fifth join -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared Certificates.LowBandsDense Certificates.LowBandsDense.Band5ShiftedScan
open Certificates.Band5Onset (u)
open Certificates.LowBandsDense.Kernel (reach)

private theorem zero_support_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {d : ℕ} [NeZero d] (hd : 16 ≤ d) (hP : StandingProfile U S P a)
    (hA : ∀ᶠ n : ℕ in U, rowResidues (S n) d ⌊u * n⌋₊ = {0}) :
    P u < 1 / 42 := by
  have hu : 0 ≤ u := by norm_num [u]
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  obtain ⟨μ, z, hL⟩ := exists_labelProfile (S := S) U hu d
  have hmass := sum_labelMass hP.toIsProfile hL
  rw [Finset.sum_eq_single 0 (fun r _ hr =>
    labelMass_eq_zero_of_notMem hL hA (by simpa using hr)) (by simp)] at hmass
  have hd' : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hbound : (d : ℝ) * P u ≤ u := by
    rw [← hmass]
    exact (labelMass_le_width (Nat.pos_of_ne_zero (NeZero.ne d)) hP hu hL 0).trans
      (max_le hu (by linarith))
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) d)
  norm_num [u] at hbound ⊢
  linarith only [hd', hbound]

private theorem key_lt {d b : ℕ} [NeZero d]
    {A : Finset (ZMod d)} {r : ZMod d} {a : ℝ} {m z : ℕ → ℝ}
    (hd : 16 ≤ d)
    (hkey : reach d (labelList A) 1 ∈ Certificates.Band5Onset.survivorMasks d b r.val)
    (hphys : Certificates.Band5Onset.Physical d b r.val (0 :: labelList A) a m z) :
    ((0 :: labelList A).map m).sum < (d : ℝ) / 42 := by
  obtain ⟨⟨D, B, R, mask⟩, hmem, hk⟩ := List.mem_filterMap.mp hkey
  have heq : D = d ∧ B = b ∧ R = r.val ∧ mask = reach d (labelList A) 1 := by
    by_cases h : D = d ∧ B = b ∧ R = r.val
    · exact ⟨h.1, h.2.1, h.2.2, by simpa [h] using hk⟩
    · simp [h, Bool.and_eq_true, and_assoc] at hk
  have hkey' : (d, b, r.val, reach d (labelList A) 1) ∈ Certificates.Band5Onset.survivors := by
    simpa only [heq.1, heq.2.1, heq.2.2.1, heq.2.2.2] using hmem
  have hlabels : Certificates.Band5Onset.labels d (reach d (labelList A) 1) = 0 :: labelList A :=
    labels_reach_one A
  rw [← hlabels] at hphys ⊢
  exact FifthAperiodic.survivor_lt hd hkey' hphys

private theorem normalized_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {d b : ℕ} [NeZero d] {A : Finset (ZMod d)} {μ z : ZMod d → ℝ}
    {c r : ZMod d} {σ : ZMod d ≃+ ZMod d} (hσ : σ c = b) (hbd : b < d) (hb₀ : b ≠ 0)
    (D : FifthProfileData U S P a s) (hg : FifthGcd U S u) (ha : a ≤ 5 / 42)
    (hc : Band5ShiftedCase U S d d r) (hd : 16 ≤ d) (hnot : ¬ FifthProfileTwo U S)
    (hL : LabelProfile U S u d μ z) (hZ : PositiveLabelOnsets U S u d A z) (hz₀ : z 0 = a)
    (hAs : Support d 3 A)
    (hA : ∀ᶠ n : ℕ in U, rowResidues (S n) d ⌊u * n⌋₊ = A)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = c)
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊u * n⌋₊ r).card)
    (hsparse : ∀ e : ℕ, 0 < e → e < d → ∀ᶠ n : ℕ in U, e ∣ leastPositive (S n) → ¬ e ∣ n →
      ∀ q : ZMod e, 2 * (windowFiber (S n) (leastPositive (S n)) e ⌊u * n⌋₊ q).card ≤
        leastPositive (S n) / e)
    (hcoverage : PreliminaryOrKey b (A.image σ) (σ r)) :
    P u < 1 / 42 := by
  have hP := D.hP
  have hphys := band5_onset_physical_of_profile hσ hP ha hL hZ hz₀ hAs.zero_mem hA hb hfib hsparse
  have hlabels := band5Labels_eq_labelList σ hAs.zero_mem
  rw [hlabels] at hphys
  let B := A.image σ
  have hB0 : (0 : ZMod d) ∈ B := (hAs.image σ).zero_mem
  have hnodup : (0 :: labelList B).Nodup := List.nodup_cons.mpr
    ⟨fun h => (Nat.lt_irrefl 0) (labelList_range h).1, (labelList_pairwise B).nodup⟩
  have hrd := ZMod.val_lt (σ r)
  have hsingle (i : ℕ) (hi : i ∈ 0 :: labelList B) :
      (massScale : ℝ) * μ (σ.symm (i : ZMod d)) ≤
        (individualUpper d b (σ r).val (reach d (labelList B) 1) (reach d (labelList B) 3) i : ℝ) :=
    band5_individualUpper_of_profile hσ hP hL hAs.zero_mem hA hb hbd hrd
      (hfib.mono fun _ h => h.2.1) hphys hi
  have habsent (W : List ℕ) (hne : W ≠ []) (hW : ∀ j ∈ W, j ∈ 0 :: labelList B)
      (hout : Certificates.Band5Transport.label d W ∉ 0 :: labelList B) :
      u ≤ (W.map fun j : ℕ => z (σ.symm (j : ZMod d))).sum := by
    have h := band5_absent_word_onsets σ hP hZ hAs.zero_mem hA W hne hW hout
    change u ≤ ((W.flatMap fun j : ℕ => [(j : ZMod d)]).map fun j => z (σ.symm j)).sum at h
    rw [← List.map_eq_flatMap, List.map_map] at h
    exact h
  have hpre := band5_preliminaryCaps_of_individual_and_pair hnodup hphys hsingle
    (fun i hi j hj _ => band5_pairUpper_of_physical B hB0 hbd hrd hphys habsent hi hj
      (hsingle i hi) (hsingle j hj))
  have hbound : ((0 :: labelList B).map fun i : ℕ => μ (σ.symm (i : ZMod d))).sum <
      (d : ℝ) / 42 := by
    rcases hcoverage with hcheck | hkey
    swap
    · exact key_lt (r := σ r) hd hkey hphys
    have hdvd := hfib.mono fun _ h => h.2.1
    have hfull : a = 0 → (∀ t : ℝ, 0 ≤ t → t ≤ u → t / d ≤ P t) → False :=
      fun ha₀ h => hnot (fifth_profile_tops_saturated_full D hg ha hc hd ha₀ h)
    refine FifthAperiodic.preliminary_lt hB0 hbd hb₀ hpre hphys hcheck ?_ ?_ ?_
    · simpa using FifthAperiodic.zero_lt D hL hfull
    · intro j _ hcomp
      rw [← hlabels] at hcomp
      simpa using FifthAperiodic.pair_lt D hσ hb hdvd hA hL hfull
        (fun ha₀ hw h => hnot (fifth_profile_tops_saturated D hg ha hc hd ha₀ hw h)) j hcomp
    · intro e he he' hed hbe
      rw [← hlabels]
      exact FifthAperiodic.coarse_lt D hσ hb hdvd hL hfull hsparse e he he' hed hbe
  rw [← hlabels, sum_band5Labels hP.toIsProfile hL hA σ] at hbound
  exact lt_of_mul_lt_mul_left (by linarith only [hbound]) (Nat.cast_nonneg (α := ℝ) d)

/-- The shifted comparison with no quotient collapse, for orders 16 through 27. -/
theorem fifth_profile_tops_aperiodic {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {d : ℕ} {r : ZMod d}
    (D : FifthProfileData U S P a s) (hg : FifthGcd U S (4 / 21)) (ha : a ≤ 5 / 42)
    (hc : Band5ShiftedCase U S d d r) (hd : 16 ≤ d) (hu : d < 28) :
    FifthProfileTwo U S := by
  by_contra hnot
  apply D.hj.not_gt
  have hP := D.hP
  have hn := D.hd
  let : NeZero d := ⟨by omega⟩
  have hu₀ : 0 ≤ u := by norm_num [u]
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) d ⌊u * n⌋₊
  by_cases hzero : A = {0}
  · exact zero_support_lt hd hP (hA.mono fun _ h => h.trans hzero)
  obtain ⟨c, hb⟩ := eventually_targetLabel U d
  have hrow : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ r ∈ rowResidues (S n) d ⌊u * n⌋₊ ∧
      Support d 3 (rowResidues (S n) d ⌊u * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) d ⌊u * n⌋₊) 3 ((n : ZMod d) - (r + r)) := by
    simpa only [u, ZMod.cast_id] using hc.row
  obtain ⟨n, hn420, hnfib, hnA, hnb, hnrow⟩ :=
    (hn.and (hc.fiber.and (hA.and (hb.and hrow)))).exists
  rw [hnA, hnb] at hnrow
  obtain ⟨-, hr, hAs, hmiss⟩ := hnrow
  have hApos : ∃ j ∈ A, j ≠ 0 := by
    by_contra! hall
    exact hzero (Finset.eq_singleton_iff_unique_mem.mpr ⟨hAs.zero_mem, hall⟩)
  obtain ⟨μ, z, hL, hZ, hz₀⟩ := exists_band5_labelOnsets hP hu₀ hA
    (hc.fiber.mono fun _ h => ⟨h.1, h.2.1⟩) hApos
  obtain ⟨σ, b, hbd, hbl, hgb, hσ⟩ := exists_divisor_target hnfib.2.2.1
  have hσc : σ c = b := hnb ▸ hσ
  have hgcd : Nat.gcd d 420 ∣ b := hgb _ (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hn420)
  have hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊u * n⌋₊ r).card :=
    hc.fiber.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩
  have ht := Band5FastEnumeration.targets_iff d (List.mem_range.mpr hc.order_lt) b
    (List.mem_range.mpr (hbl.trans hc.order_lt))
  obtain ⟨τ, hτ, hcheck⟩ := Band5Scan.checked_representatives_through27 d b hu
    (ht.mpr ⟨by omega, hc.order_missing, hc.order_ne_eleven, hc.order_ne_thirteen,
      hbd, hbl, hgcd⟩) (σ r)
  have hστ : (σ.trans τ) c = b := (congrArg τ hσc).trans hτ
  have hmiss' : ¬ WordSum (A.image (σ.trans τ)) 3 ((b : ZMod d) - ((σ.trans τ) r + (σ.trans τ) r)) := by
    intro h
    apply hmiss
    apply (wordSum_image_iff (σ.trans τ)).mp
    simpa only [map_sub, map_add, hστ] using h
  have hb₀ : b ≠ 0 := (Nat.pos_of_dvd_of_pos hbd (NeZero.pos d)).ne'
  exact normalized_lt hστ hbl hb₀ D hg ha hc hd hnot hL hZ hz₀ hAs hA hb hfib hc.sparse
    (Band5FastEnumeration.passes_or_has_certificate_fast (hAs.image (σ.trans τ))
      (Finset.mem_image_of_mem _ hr) hmiss' hcheck)

end Erdos361.Reciprocal
