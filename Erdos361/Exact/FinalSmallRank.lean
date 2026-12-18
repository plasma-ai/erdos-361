module

public import Erdos361.Certificates.Row6PairCap.Classes
public import Erdos361.UpperBound.General.OriginalRankReceiver
import Erdos361.Certificates.Row6PairCap.BoundedData
import all Erdos361.Certificates.Row6PairCap.BoundedSound
import Erdos361.Certificates.Row6PairCap.LargeData
import all Erdos361.Certificates.Row6PairCap.LargeSound
import Erdos361.Certificates.Row6PairCap.SmallCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict rank bounds at the final switch

Use a common budget below the switch value for all seventeen scale classes.
The rank witnesses and breakpoint arithmetic are those of row 6.
-/

@[expose] public section

open Filter MeasureTheory Set

namespace Erdos361.Certificates.Row6PairCap

/-- Lower the budget by 1/200000 to exclude equality. -/
private def strictTarget : NQ := ⟨149993, 1399999⟩

private def strictClasses : List (NQ × NQ) :=
  (⟨1, 24⟩, ⟨149, 319⟩) :: (⟨0, 0⟩, ⟨37, 83⟩) :: smallClasses

private def strictBounds (lo C : NQ) (i : Index) : Bool :=
  let ell := NQ.tsub (NQ.ofNat 1) C
  let paired := rankLower lo ell 2
  let budget := NQ.nsmul i.e strictTarget
  (charges lo ell i).zipIdx.all fun (charge, r) =>
    let other := Nat.sub (Nat.sub i.q0 r) 1
    Nat.blt i.q0 (Nat.succ (Nat.mul 2 r)) ||
      (prefixOK lo budget paired r r charge &&
        (Nat.blt (rankCount i.e) other || prefixOK lo budget paired other r charge))

private def strictBands (lo C : NQ) : NQ → NQ → List Band → Bool
  | left, area, [] => NQ.le rankEnd left && NQ.le left rankEnd &&
      NQ.le (bandScore lo C left area) strictTarget
  | left, area, band :: bands =>
    let next := NQ.add area (NQ.mul (NQ.tsub band.right left) (bandWidth lo C band.arity))
    NQ.le left band.right && NQ.le band.right rankEnd &&
      (Nat.beq band.arity 0 || breakpointOK band.arity left) &&
      NQ.le (bandScore lo C left area) strictTarget &&
      NQ.le (bandScore lo C band.right next) strictTarget &&
      strictBands lo C band.right next bands

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem strictChecks : strictClasses.all (fun p =>
    indices.all (strictBounds p.1 p.2) &&
      strictBands p.1 p.2 (NQ.ofNat 0) (NQ.ofNat 0) rankBands) = true := by
  decide +kernel

private theorem strictTarget_val : (strictTarget.val : ℝ) = 149993 / 1400000 := by
  norm_num [strictTarget, NQ.val, NQ.den]

private theorem strictBounds_sound {lo C : NQ} {i : Index} (h : strictBounds lo C i = true)
    (hq : rankCount i.e + 1 ≤ i.q0) (hlen : i.arities.length = rankCount i.e)
    (hC : C.val ≤ 1) {ν : ℕ} (hν : ν ≤ rankCount i.e) :
    (37 / 84 : ℝ) - lo.val + (∑ j ∈ Finset.Icc 1 (unpairedRankCount ν i.q0),
      ((37 / 84 : ℝ) - max (lo.val : ℝ) ((1 - C.val) / (i.arity j : ℝ)))) +
      ((ν - unpairedRankCount ν i.q0 : ℕ) : ℝ) *
        ((37 / 84 : ℝ) - max (lo.val : ℝ) ((1 - C.val) / 2)) ≤ (i.e : ℝ) * (149993 / 1400000) := by
  let r := unpairedRankCount ν i.q0
  have hr : r ≤ ν := min_le_left _ _
  have hr' : r ≤ i.arities.length := hlen ▸ hr.trans hν
  let ell := NQ.tsub (NQ.ofNat 1) C
  let charge := (charges lo ell i)[r]?.getD (NQ.ofNat 0)
  have hrlen : r < (charges lo ell i).length := by simp only [charges_eq, List.length_scanl]; omega
  have hmem : (charge, r) ∈ (charges lo ell i).zipIdx := by
    apply List.mem_zipIdx_iff_getElem?.mpr
    dsimp only [charge]
    rw [getElem?_pos (charges lo ell i) r hrlen, Option.getD_some]
  have hrow := List.all_eq_true.mp h (charge, r) hmem
  have hqν : ν + 1 ≤ i.q0 := by omega
  have hrq : r ≤ i.q0 - ν - 1 := min_le_right _ _
  have hline : prefixOK lo (NQ.nsmul i.e strictTarget) (rankLower lo ell 2) ν r charge = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.mul_eq, Nat.sub_eq] at hrow
    rcases hrow with hbad | ⟨hone, hother⟩
    · omega
    by_cases heq : r = ν
    · exact heq ▸ hone
    have hmin : r = i.q0 - ν - 1 := by
      by_contra hne
      have : ν ≤ i.q0 - ν - 1 := by
        by_contra! hlt
        exact hne (min_eq_right hlt.le)
      exact heq (min_eq_left this)
    have hotherEq : i.q0 - r - 1 = ν := by omega
    rcases hother with hbad | hgood
    · omega
    · simpa only [hotherEq] using hgood
  simp only [prefixOK, NQ.le_iff, charge] at hline
  have hcmp : ((NQ.nsmul (Nat.succ ν) boundedCutoff).val : ℝ) ≤
    ((NQ.add (NQ.add (NQ.add (NQ.nsmul i.e strictTarget) lo)
      ((charges lo ell i)[r]?.getD (NQ.ofNat 0)))
      (NQ.nsmul (ν - r) (rankLower lo ell 2))).val : ℝ) := by
    exact_mod_cast hline
  simp only [NQ.val_nsmul, NQ.val_add, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast,
    Nat.cast_succ, boundedCutoff_val, strictTarget_val, charges_val lo ell i hr', rankLower_val,
    show (ell.val : ℝ) = 1 - C.val from ell_val C hC] at hcmp
  change (37 / 84 : ℝ) - lo.val + (∑ j ∈ Finset.Icc 1 r,
    ((37 / 84 : ℝ) - max (lo.val : ℝ) ((1 - C.val) / (i.arity j : ℝ)))) +
    ((ν - r : ℕ) : ℝ) * ((37 / 84 : ℝ) - max (lo.val : ℝ) ((1 - C.val) / 2)) ≤
      (i.e : ℝ) * (149993 / 1400000)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
  simp only [Nat.add_sub_cancel, Nat.cast_sub hr] at hcmp ⊢
  linarith only [hcmp]

private theorem strictBands_sound_aux {lo C : NQ}
    (hlo : (lo.val : ℝ) ≤ 37 / 84) (hC : (C.val : ℝ) ≤ 1)
    (hp : (1 - (C.val : ℝ)) / 2 ≤ 37 / 84) :
    ∀ (bands : List Band) (left area : NQ), strictBands lo C left area bands = true →
    (∫ t in (0 : ℝ)..(left.val : ℝ),
      (37 / 84 - classRankStep 105 201 399 40 lo.val (1 - (C.val : ℝ)) t)) ≤ area.val →
    ∀ (z : ℝ), (left.val : ℝ) ≤ z → z ≤ 5 / 18 →
      (37 / 84 - (lo.val : ℝ)) / 201 +
        (∫ t in (0 : ℝ)..z, (37 / 84 - classRankStep 105 201 399 40 lo.val (1 - (C.val : ℝ)) t)) +
        (5 / 9 - 2 * z) * (37 / 84 - (1 - (C.val : ℝ)) / 2) ≤ 149993 / 1400000 := by
  intro bands
  induction bands with
  | nil =>
    intro left area h harea z hz₁ hz₂
    simp only [strictBands, Bool.and_eq_true, NQ.le_iff] at h
    have hend : (rankEnd.val : ℝ) = 5 / 18 := by norm_num [rankEnd, NQ.val, NQ.den]
    have hlast : (5 / 18 : ℝ) ≤ left.val :=
      hend ▸ (by exact_mod_cast h.1.1 : (rankEnd.val : ℝ) ≤ left.val)
    have heq : z = (left.val : ℝ) := by linarith only [hlast, hz₁, hz₂]
    subst z
    have hs : ((bandScore lo C left area).val : ℝ) ≤ (strictTarget.val : ℝ) := by
      exact_mod_cast h.2
    rw [bandScore_val hlo hC hp hz₂] at hs
    rw [strictTarget_val] at hs
    linarith only [harea, hs]
  | cons band bands ih =>
    intro left area h harea z hz₁ hz₂
    let right := band.right
    let w := bandWidth lo C band.arity
    let next := NQ.add area (NQ.mul (NQ.tsub right left) w)
    let f (t : ℝ) := 37 / 84 - classRankStep 105 201 399 40 lo.val (1 - (C.val : ℝ)) t
    have hf : Antitone f := fun _ _ hle =>
      sub_le_sub_left (classRankStep_monotone 105 201 399 40 _ _ hle) _
    simp only [strictBands, Bool.and_eq_true, NQ.le_iff] at h
    have hends := h.1.1.1.1.1
    have hend := h.1.1.1.1.2
    have ha := h.1.1.1.2
    have hscoreL := h.1.1.2
    have hscoreR := h.1.2
    have hrest := h.2
    have hlr : (left.val : ℝ) ≤ right.val := by exact_mod_cast hends
    have hR : (right.val : ℝ) ≤ 5 / 18 := by
      have hh : (right.val : ℝ) ≤ rankEnd.val := by exact_mod_cast hend
      rw [show (rankEnd.val : ℝ) = 5 / 18 by norm_num [rankEnd, NQ.val, NQ.den]] at hh
      exact hh
    have hL : (left.val : ℝ) ≤ 5 / 18 := hlr.trans hR
    have hnext : (next.val : ℝ) = area.val + (right.val - (left.val : ℝ)) * w.val := by
      simp only [next, NQ.val_add, NQ.val_mul, NQ.val_tsub, Rat.cast_add, Rat.cast_mul,
        Rat.cast_max, Rat.cast_sub, Rat.cast_zero, max_eq_left (sub_nonneg.mpr hlr)]
    have hintegral (y : ℝ) (hy : (left.val : ℝ) ≤ y) :
        (∫ t in (0 : ℝ)..y, f t) ≤ area.val + (y - (left.val : ℝ)) * w.val := by
      have hrect := intervalIntegral.integral_mono_on (μ := volume) hy hf.intervalIntegrable
        (intervalIntegrable_const (c := (w.val : ℝ)))
        (fun t ht => bandWidth_sound hC ht.1 ha)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hrect
      rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume) hf.intervalIntegrable
        hf.intervalIntegrable]
      exact add_le_add harea hrect
    by_cases hz : z ≤ (right.val : ℝ)
    · have hzint := hintegral z hz₁
      have hsL : ((bandScore lo C left area).val : ℝ) ≤ (strictTarget.val : ℝ) := by
        exact_mod_cast hscoreL
      have hsR : ((bandScore lo C right next).val : ℝ) ≤ (strictTarget.val : ℝ) := by
        exact_mod_cast hscoreR
      rw [bandScore_val hlo hC hp hL] at hsL
      rw [bandScore_val hlo hC hp hR, hnext] at hsR
      rw [strictTarget_val] at hsL hsR
      change (37 / 84 - (lo.val : ℝ)) / 201 + (∫ t in (0 : ℝ)..z, f t) +
        (5 / 9 - 2 * z) * (37 / 84 - (1 - (C.val : ℝ)) / 2) ≤ _
      rcases le_total (w.val : ℝ) (2 * (37 / 84 - (1 - (C.val : ℝ)) / 2)) with ha | ha
      · nlinarith only [hzint, hsL, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz₁)
          (sub_nonpos.mpr ha)]
      · nlinarith only [hzint, hsR, mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr ha)]
    · refine ih right next hrest ?_ z (le_of_not_ge hz) hz₂
      rw [hnext]
      exact hintegral right.val hlr

/-- The checked rectangle chain bounds the rank envelope over the full normalized rank interval. -/
private theorem strictBands_sound {lo C : NQ} {bands : List Band}
    (h : strictBands lo C (NQ.ofNat 0) (NQ.ofNat 0) bands = true)
    (hlo : (lo.val : ℝ) ≤ 37 / 84) (hC : (C.val : ℝ) ≤ 1)
    (hp : (1 - (C.val : ℝ)) / 2 ≤ 37 / 84) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 5 / 18) :
    (37 / 84 - (lo.val : ℝ)) / 201 +
      (∫ t in (0 : ℝ)..z, (37 / 84 - classRankStep 105 201 399 40 lo.val (1 - (C.val : ℝ)) t)) +
      (5 / 9 - 2 * z) * (37 / 84 - (1 - (C.val : ℝ)) / 2) ≤ 149993 / 1400000 := by
  apply strictBands_sound_aux hlo hC hp bands _ _ h
  · simp [NQ.val_ofNat]
  · simpa [NQ.val_ofNat] using hz
  · exact hz'

end Erdos361.Certificates.Row6PairCap

namespace Erdos361.Reciprocal

open Certificates Certificates.Row6PairCap

private theorem strict_rank {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {l C : NQ} (hlC : (l, C) ∈ strictClasses)
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha : (l.val : ℝ) ≤ a)
    {e : ℕ} {b : ZMod e} {T : Finset (ZMod e)} (he : 17 ≤ e) (heOdd : Odd e) (hb0 : b ≠ 0)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e)
    (htail : ∀ c ∈ T, LabelTail U S e c C.val) :
    P (37 / 84) < 3 / 28 := by
  have hchecks := List.all_eq_true.mp strictChecks _ hlC
  simp only [Bool.and_eq_true] at hchecks
  obtain ⟨hls, hC, hCs, hbase, hcutoff⟩ :
      (l.val : ℝ) ≤ 37 / 84 ∧ 0 ≤ (C.val : ℝ) ∧ (C.val : ℝ) < 1 - 37 / 84 ∧
        (l.val : ℝ) ≤ (1 - C.val) / 2 ∧ (1 - (C.val : ℝ)) / 2 ≤ 37 / 84 := by
    simp only [strictClasses, List.mem_cons, Prod.mk.injEq] at hlC
    rcases hlC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
    · norm_num [NQ.val, NQ.den]
    · norm_num [NQ.val, NQ.den]
    · exact (smallClass_bounds h).2
  have hmiss : ¬ e ∣ 4620 := by
    intro hdiv
    obtain ⟨n, hn, hnc⟩ := (hb.and hclass).exists
    exact hb0 (hn ▸ (ZMod.natCast_eq_zero_iff n e).mpr (hdiv.trans hnc))
  apply lt_of_le_of_lt _ (show (149993 / 1400000 : ℝ) < 3 / 28 by norm_num)
  by_cases h199 : e ≤ 199
  · have he' : e ∈ indices.map Index.e := by
      rw [indices_e]
      exact mem_indexRange he h199 heOdd hmiss
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he'
    have hok := List.all_eq_true.mp indices_ok i hi
    have hvalid := indexOK_sound hok
    have hlen : i.arities.length = rankCount i.e := by
      simp only [indexOK, Bool.and_eq_true, Nat.beq_eq] at hok
      exact hok.1.1.1.1.2
    have hc : C.val ≤ 1 := by exact_mod_cast (show (C.val : ℝ) ≤ 1 by linarith)
    apply profile_le_of_halfSupport_boundedRankCaps hP (by norm_num) (by norm_num) ha hls hC hCs
      hb hclass T hT₀ hT htail i.arity hvalid.pairLower hvalid.repeatOK hvalid.pairOK
    intro ν hν
    unfold boundedRankReceiverEnvelope
    apply (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < i.e))).mpr
    have hs := strictBounds_sound (lo := l) (C := C) (i := i)
      (List.all_eq_true.mp hchecks.1 i hi) hvalid.pairLower hlen hc hν
    simpa only [mul_comm] using hs
  · have he201 : 201 ≤ e := by obtain ⟨k, hk⟩ := heOdd; omega
    exact profile_le_of_halfSupport_largeRankCap hP (by norm_num) (by norm_num) ha hbase hcutoff
      hC hCs (by norm_num) he201 (by norm_num) heOdd hb
      (hclass.mono fun _ h => (by norm_num : 105 ∣ 4620).trans h) T hT₀ hT htail
      fun z hz => strictBands_sound (lo := l) (C := C) (bands := rankBands)
        hchecks.2 hls (by linarith) hcutoff hz.1 hz.2

/-- The full pair cap uses tails from 149/320. -/
theorem final_rank {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha : 1 / 25 ≤ a) {e : ℕ} {b : ZMod e} {T : Finset (ZMod e)} (he : 17 ≤ e)
    (heOdd : Odd e) (hb0 : b ≠ 0) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hT₀ : 0 ∈ T)
    (hT : 2 * T.card + 1 = e) (htail : ∀ c ∈ T, LabelTail U S e c (149 / 320)) :
    P (37 / 84) < 3 / 28 := by
  refine strict_rank (l := ⟨1, 24⟩) (C := ⟨149, 319⟩)
    List.mem_cons_self hP hclass ?_ he heOdd hb0 hb hT₀ hT ?_
  · simpa [NQ.val, NQ.den] using ha
  · simpa [NQ.val, NQ.den] using htail

/-- Tails from the cutoff itself suffice even when the minimum scale is zero. -/
theorem final_rank_short {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha : 0 ≤ a) {e : ℕ} {b : ZMod e} {T : Finset (ZMod e)} (he : 17 ≤ e)
    (heOdd : Odd e) (hb0 : b ≠ 0) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hT₀ : 0 ∈ T)
    (hT : 2 * T.card + 1 = e) (htail : ∀ c ∈ T, LabelTail U S e c (37 / 84)) :
    P (37 / 84) < 3 / 28 := by
  refine strict_rank (l := ⟨0, 0⟩) (C := ⟨37, 83⟩)
    (List.mem_cons_of_mem _ List.mem_cons_self) hP hclass ?_ he heOdd hb0 hb hT₀ hT ?_
  · simpa [NQ.val, NQ.den] using ha
  · simpa [NQ.val, NQ.den] using htail

/-- Every small-scale class has a strict rank bound at its certified height. -/
theorem final_rank_small {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {l C : Certificates.NQ} (hlC : (l, C) ∈ smallClasses)
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha : (l.val : ℝ) ≤ a)
    {e : ℕ} {b : ZMod e} {T : Finset (ZMod e)} (he : 17 ≤ e) (heOdd : Odd e) (hb0 : b ≠ 0)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e)
    (htail : ∀ c ∈ T, LabelTail U S e c C.val) :
    P (37 / 84) < 3 / 28 := by
  exact strict_rank (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hlC))
    hP hclass ha he heOdd hb0 hb hT₀ hT htail

end Erdos361.Reciprocal
