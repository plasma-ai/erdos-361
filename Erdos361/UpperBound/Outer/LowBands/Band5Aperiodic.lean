module

public import Erdos361.Certificates.LowBandsDense.Band5Aperiodic
public import Erdos361.UpperBound.Outer.LowBands.Band5Join
public import Erdos361.UpperBound.Outer.LowBands.Band5OnsetPhysical
import Erdos361.UpperBound.Outer.LowBands.Band5Preliminary
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Outer.LowBands.Band5PreliminaryIndividual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Profile comparison for a checked aperiodic Band 5 slice -/

@[expose] public section

open Filter

namespace Erdos361

open Shared Certificates.LowBandsDense Certificates.LowBandsDense.Band5ShiftedScan
open Certificates.Band5Onset (u)
open Certificates.LowBandsDense.Kernel (reach)

/-- A profile with only the zero label is below the join bound at every order at least eight. -/
theorem band5_zeroSupport_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {d : ℕ} [NeZero d] (hd : 8 ≤ d) (hP : StandingProfile U S P a)
    (hA : ∀ᶠ n : ℕ in U, rowResidues (S n) d ⌊u * n⌋₊ = {0}) :
    P u ≤ 1 / 42 := by
  have hu : 0 ≤ u := by norm_num [u]
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  obtain ⟨μ, z, hL⟩ := exists_labelProfile (S := S) U hu d
  have hmass := sum_labelMass hP.toIsProfile hL
  rw [Finset.sum_eq_single 0 (fun r _ hr =>
    labelMass_eq_zero_of_notMem hL hA (by simpa using hr)) (by simp)] at hmass
  have hd' : (8 : ℝ) ≤ d := by exact_mod_cast hd
  have hbound : (d : ℝ) * P u ≤ u := by
    rw [← hmass]
    exact (labelMass_le_width (Nat.pos_of_ne_zero (NeZero.ne d)) hP hu hL 0).trans
      (max_le hu (by linarith))
  exact le_of_mul_le_mul_left (by norm_num [u] at hbound ⊢; linarith) (by positivity : 0 < (d : ℝ))

/-- A covered normalized slice bounds the original profile using its least-label onsets. -/
theorem band5_aperiodic_le_of_normalized_coverage {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {d b : ℕ} [NeZero d] {A : Finset (ZMod d)} {μ z : ZMod d → ℝ}
    {c r : ZMod d} {σ : ZMod d ≃+ ZMod d} (hσ : σ c = b) (hbd : b < d)
    (hP : StandingProfile U S P a) (ha : a ≤ 5 / 42)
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
    P u ≤ 1 / 42 := by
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
  have hbound := sum_le_of_preliminary_or_key hcoverage hpre hphys
  rw [← hlabels, sum_band5Labels hP.toIsProfile hL hA σ] at hbound
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  exact le_of_mul_le_mul_left (by linarith) hd

/-- A checked normalized slice bounds the original profile using its least-label onsets. -/
theorem band5_aperiodic_le_of_normalized_data {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {d b : ℕ} [NeZero d] {A : Finset (ZMod d)} {μ z : ZMod d → ℝ}
    {c r : ZMod d} {σ : ZMod d ≃+ ZMod d} (hσ : σ c = b) (hbd : b < d)
    (hP : StandingProfile U S P a) (ha : a ≤ 5 / 42)
    (hL : LabelProfile U S u d μ z) (hZ : PositiveLabelOnsets U S u d A z) (hz₀ : z 0 = a)
    (hAs : Support d 3 A) (hr : r ∈ A) (hmiss : ¬ WordSum A 3 (c - (r + r)))
    (hA : ∀ᶠ n : ℕ in U, rowResidues (S n) d ⌊u * n⌋₊ = A)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = c)
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊u * n⌋₊ r).card)
    (hsparse : ∀ e : ℕ, 0 < e → e < d → ∀ᶠ n : ℕ in U, e ∣ leastPositive (S n) → ¬ e ∣ n →
      ∀ q : ZMod e, 2 * (windowFiber (S n) (leastPositive (S n)) e ⌊u * n⌋₊ q).card ≤
        leastPositive (S n) / e)
    (hcheck : Certificates.LowBandsDense.Band5FastEnumeration.checkPrefix d b (σ r).val [] = true) :
    P u ≤ 1 / 42 := by
  have hmiss' : ¬ WordSum (A.image σ) 3 ((b : ZMod d) - (σ r + σ r)) := by
    intro h
    apply hmiss
    apply (wordSum_image_iff σ).mp
    simpa only [map_sub, map_add, hσ] using h
  exact band5_aperiodic_le_of_normalized_coverage hσ hbd hP ha hL hZ hz₀ hAs hA hb hfib hsparse
    (Band5FastEnumeration.passes_or_has_certificate_fast (hAs.image σ)
      (Finset.mem_image_of_mem σ hr) hmiss' hcheck)

/-- After normalizing the target, it suffices to cover one mark in each orbit of
the automorphisms that fix that target. -/
theorem band5_aperiodic_shiftedCase_le_of_coverage
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {d : ℕ} {r : ZMod d} (hP : StandingProfile U S P a)
    (ha : a ≤ 5 / 42) (hn : ∀ᶠ n : ℕ in U, 420 ∣ n) (hc : Band5ShiftedCase U S d d r)
    (hcover : ∀ b < d, b ∣ d → Nat.gcd d 420 ∣ b → ∀ j : ZMod d,
      ∃ τ : ZMod d ≃+ ZMod d, τ (b : ZMod d) = b ∧
        CoversMark d b (τ j)) :
    P u ≤ 1 / 42 := by
  have hd6 := hc.quotient_ge
  have h6 : d ≠ 6 := fun h => hc.order_missing (h.symm ▸ (by decide : 6 ∣ 420))
  have h7 : d ≠ 7 := fun h => hc.order_missing (h.symm ▸ (by decide : 7 ∣ 420))
  have hd8 : 8 ≤ d := by omega
  let : NeZero d := ⟨by omega⟩
  have hu : 0 ≤ u := by norm_num [u]
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) d ⌊u * n⌋₊
  by_cases hzero : A = {0}
  · exact band5_zeroSupport_le hd8 hP (hA.mono fun _ h => h.trans hzero)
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
  obtain ⟨μ, z, hL, hZ, hz₀⟩ := exists_band5_labelOnsets hP hu hA
    (hc.fiber.mono fun _ h => ⟨h.1, h.2.1⟩) hApos
  obtain ⟨σ, b, hbd, hbl, hgb, hσ⟩ := exists_divisor_target hnfib.2.2.1
  have hσc : σ c = b := hnb ▸ hσ
  have hg : Nat.gcd d 420 ∣ b := hgb _ (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hn420)
  have hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊u * n⌋₊ r).card :=
    hc.fiber.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩
  obtain ⟨τ, hτ, hcovered⟩ := hcover b hbl hbd hg (σ r)
  have hστ : (σ.trans τ) c = b := (congrArg τ hσc).trans hτ
  have hmiss' : ¬ WordSum (A.image (σ.trans τ)) 3 ((b : ZMod d) - ((σ.trans τ) r + (σ.trans τ) r)) := by
    intro h
    apply hmiss
    apply (wordSum_image_iff (σ.trans τ)).mp
    simpa only [map_sub, map_add, hστ] using h
  exact band5_aperiodic_le_of_normalized_coverage hστ hbl hP ha hL hZ hz₀ hAs hA hb hfib
    hc.sparse (hcovered _ (hAs.image (σ.trans τ)) (Finset.mem_image_of_mem _ hr) hmiss')

/-- After normalizing the target, it suffices to check one mark in each orbit of
the automorphisms that fix that target. -/
theorem band5_aperiodic_shiftedCase_le_of_representatives
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {d : ℕ} {r : ZMod d} (hP : StandingProfile U S P a)
    (ha : a ≤ 5 / 42) (hn : ∀ᶠ n : ℕ in U, 420 ∣ n) (hc : Band5ShiftedCase U S d d r)
    (hscan : ∀ b < d, b ∣ d → Nat.gcd d 420 ∣ b → ∀ j : ZMod d,
      ∃ τ : ZMod d ≃+ ZMod d, τ (b : ZMod d) = b ∧
        Certificates.LowBandsDense.Band5FastEnumeration.checkPrefix d b (τ j).val [] = true) :
    P u ≤ 1 / 42 := by
  apply band5_aperiodic_shiftedCase_le_of_coverage hP ha hn hc
  intro b hbl hbd hg j
  obtain ⟨τ, hτ, hcheck⟩ := hscan b hbl hbd hg j
  let : NeZero d := ⟨(Nat.zero_lt_of_lt hbl).ne'⟩
  exact ⟨τ, hτ, fun _ hAs hr hmiss =>
    Band5FastEnumeration.passes_or_has_certificate_fast hAs hr hmiss hcheck⟩

/-- At the full shifted order, only the normalized finite scan is needed. -/
theorem band5_aperiodic_shiftedCase_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {d : ℕ} {r : ZMod d} (hP : StandingProfile U S P a)
    (ha : a ≤ 5 / 42) (hn : ∀ᶠ n : ℕ in U, 420 ∣ n) (hc : Band5ShiftedCase U S d d r)
    (hscan : ∀ b < d, b ∣ d → Nat.gcd d 420 ∣ b → ∀ j < d,
      Certificates.LowBandsDense.Band5FastEnumeration.checkPrefix d b j [] = true) :
    P u ≤ 1 / 42 := by
  apply band5_aperiodic_shiftedCase_le_of_representatives hP ha hn hc
  intro b hbl hbd hg j
  let : NeZero d := ⟨by omega⟩
  exact ⟨AddEquiv.refl _, rfl, hscan b hbl hbd hg j.val (ZMod.val_lt j)⟩

end Erdos361
