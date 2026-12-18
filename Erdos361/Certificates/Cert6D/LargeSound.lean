module

public import Erdos361.Certificates.Cert6D.Large
public import Erdos361.UpperBound.General.RankBreakpoints
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Soundness of the large-order rank rectangle check -/

@[expose] public section

open MeasureTheory Set

namespace Erdos361.Certificates.Cert6D

/-- A checked left endpoint bounds the breakpoint of its repeat arity. -/
private theorem breakpointOK_sound {k : ℕ} {x : NQ} (h : breakpointOK k x = true) :
    k ∈ Finset.Icc 2 40 ∧ classRankBreakpoint 105 201 399 k ≤ x.val := by
  simp only [breakpointOK, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, NQ.le_iff] at h
  refine ⟨Finset.mem_Icc.mpr h.1.1, ?_⟩
  unfold classRankBreakpoint
  apply Finset.max'_le
  intro c hc
  rcases Finset.mem_insert.mp hc with rfl | hc
  · have hpos : 0 < 2 * k := by omega
    simpa only [NQ.val_add, Nat.mul_eq, NQ.val_ofFrac _ hpos,
      NQ.val_ofFrac _ (by decide : 0 < 201), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h.1.2
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hd, hodd, hnd⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd₀, hd₁⟩ := Finset.mem_Icc.mp hd
    have hm := h.2 d (List.mem_range'_1.mpr ⟨hd₀, by omega⟩)
    have ho : Nat.mod d 2 ≠ 0 := by
      have he : d % 2 = 1 := Nat.odd_iff.mp hodd
      change Nat.mod d 2 = 1 at he
      rw [he]
      decide
    have hn : Nat.mod 105 d ≠ 0 := fun hz => hnd (Nat.dvd_of_mod_eq_zero hz)
    simp only [Bool.or_eq_true, Nat.beq_eq, ho, hn, false_or] at hm
    have hle := (NQ.le_iff _ _).mp hm
    rw [NQ.val_ofFrac _ (by omega : 0 < d)] at hle
    exact hle

/-- A passing rectangle bounds the integrand wherever its left endpoint has been reached. -/
private theorem bandWidth_sound {cutoff lo C x : NQ} {band : Band} {t : ℝ}
    (hC : (C.val : ℝ) ≤ 1) (hleft : (x.val : ℝ) ≤ t)
    (hband : (Nat.beq band.arity 0 || breakpointOK band.arity x) = true) :
    (cutoff.val : ℝ) - classRankStep 105 201 399 40 lo.val (1 - (C.val : ℝ)) t ≤
      ((bandWidthAt cutoff lo C band.arity).val : ℝ) := by
  let G := classRankStep 105 201 399 40 lo.val (1 - (C.val : ℝ)) t
  have ha : (lo.val : ℝ) ≤ G :=
    Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hrepeat : (1 - (C.val : ℝ)) / (band.arity : ℝ) ≤ G := by
    rcases (Bool.or_eq_true_iff.mp hband) with hzero | hcheck
    · rw [Nat.beq_eq.mp hzero, Nat.cast_zero, div_zero]
      exact (by exact_mod_cast lo.val_nonneg : (0 : ℝ) ≤ lo.val).trans ha
    · obtain ⟨hk, hx⟩ := breakpointOK_sound hcheck
      have hθ : (classRankBreakpoint 105 201 399 band.arity : ℝ) ≤ t :=
        (by exact_mod_cast hx : (classRankBreakpoint 105 201 399 band.arity : ℝ) ≤ x.val).trans hleft
      apply Finset.le_max' (rankStepCandidates 105 201 399 40 lo.val (1 - (C.val : ℝ)) t)
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hk, hθ⟩))
  unfold bandWidthAt
  simp only [NQ.val_tsub, NQ.val_max, NQ.val_divNat, NQ.val_ofNat, Rat.cast_max,
    Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_zero]
  rw [Nat.cast_one]
  rw [max_eq_left (sub_nonneg.mpr hC)]
  exact (sub_le_sub_left (max_le ha hrepeat) _).trans (le_max_left _ _)

/-- Interpret the kernel score at a point of the rank domain. -/
private theorem bandScore_val {cutoff lo C z area : NQ}
    (hlo : (lo.val : ℝ) ≤ (cutoff.val : ℝ)) (hC : (C.val : ℝ) ≤ 1)
    (hp : (1 - (C.val : ℝ)) / 2 ≤ (cutoff.val : ℝ)) (hz : (z.val : ℝ) ≤ 5 / 18) :
    ((bandScoreAt cutoff lo C z area).val : ℝ) = ((cutoff.val : ℝ) - (lo.val : ℝ)) / 201 + area.val +
      (5 / 9 - 2 * (z.val : ℝ)) * ((cutoff.val : ℝ) - (1 - (C.val : ℝ)) / 2) := by
  simp only [bandScoreAt, NQ.val_add, NQ.val_divNat, NQ.val_tsub, NQ.val_mul, NQ.val_nsmul,
    NQ.val_ofNat, NQ.val_ofFrac _ (by decide : 0 < 9), Rat.cast_add, Rat.cast_div,
    Rat.cast_sub, Rat.cast_mul, Rat.cast_max, Rat.cast_zero]
  norm_num only [Nat.cast_one, Nat.cast_ofNat]
  rw [max_eq_left (sub_nonneg.mpr hlo), max_eq_left (sub_nonneg.mpr hC),
    max_eq_left (sub_nonneg.mpr hp), max_eq_left (by linarith : 0 ≤ (5 / 9 : ℝ) - 2 * z.val)]

/-- Certified real comparisons of the rank envelope over a chain of upper rectangles. -/
private theorem bandsOKAt_sound_aux {cutoff target lo C : NQ}
    (hlo : (lo.val : ℝ) ≤ (cutoff.val : ℝ)) (hC : (C.val : ℝ) ≤ 1)
    (hp : (1 - (C.val : ℝ)) / 2 ≤ (cutoff.val : ℝ)) :
    ∀ (bands : List Band) (left area : NQ), bandsOKAt cutoff target lo C left area bands = true →
    (∫ t in (0 : ℝ)..(left.val : ℝ),
      ((cutoff.val : ℝ) - classRankStep 105 201 399 40 lo.val (1 - (C.val : ℝ)) t)) ≤ area.val →
    ∀ (z : ℝ), (left.val : ℝ) ≤ z → z ≤ 5 / 18 →
      ((cutoff.val : ℝ) - (lo.val : ℝ)) / 201 +
        (∫ t in (0 : ℝ)..z, ((cutoff.val : ℝ) - classRankStep 105 201 399 40 lo.val (1 - (C.val : ℝ)) t)) +
        (5 / 9 - 2 * z) * ((cutoff.val : ℝ) - (1 - (C.val : ℝ)) / 2) ≤ target.val := by
  intro bands
  induction bands with
  | nil =>
    intro left area h harea z hz₁ hz₂
    simp only [bandsOKAt, Bool.and_eq_true, NQ.le_iff] at h
    have hend : (rankEnd.val : ℝ) = 5 / 18 := by norm_num [rankEnd, NQ.val, NQ.den]
    have hlast : (5 / 18 : ℝ) ≤ left.val :=
      hend ▸ (by exact_mod_cast h.1.1 : (rankEnd.val : ℝ) ≤ left.val)
    have heq : z = (left.val : ℝ) := by linarith only [hlast, hz₁, hz₂]
    subst z
    have hs : ((bandScoreAt cutoff lo C left area).val : ℝ) ≤ (target.val : ℝ) := by
      exact_mod_cast h.2
    rw [bandScore_val hlo hC hp hz₂] at hs
    linarith only [harea, hs]
  | cons band bands ih =>
    intro left area h harea z hz₁ hz₂
    let right := band.right
    let w := bandWidthAt cutoff lo C band.arity
    let next := NQ.add area (NQ.mul (NQ.tsub right left) w)
    let f (t : ℝ) := (cutoff.val : ℝ) - classRankStep 105 201 399 40 lo.val (1 - (C.val : ℝ)) t
    have hf : Antitone f := fun _ _ hle =>
      sub_le_sub_left (classRankStep_monotone 105 201 399 40 _ _ hle) _
    simp only [bandsOKAt, Bool.and_eq_true, NQ.le_iff] at h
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
        (fun t ht => bandWidth_sound (cutoff := cutoff) hC ht.1 ha)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hrect
      rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume) hf.intervalIntegrable
        hf.intervalIntegrable]
      exact add_le_add harea hrect
    by_cases hz : z ≤ (right.val : ℝ)
    · have hzint := hintegral z hz₁
      have hsL : ((bandScoreAt cutoff lo C left area).val : ℝ) ≤ (target.val : ℝ) := by
        exact_mod_cast hscoreL
      have hsR : ((bandScoreAt cutoff lo C right next).val : ℝ) ≤ (target.val : ℝ) := by
        exact_mod_cast hscoreR
      rw [bandScore_val hlo hC hp hL] at hsL
      rw [bandScore_val hlo hC hp hR, hnext] at hsR
      change ((cutoff.val : ℝ) - (lo.val : ℝ)) / 201 + (∫ t in (0 : ℝ)..z, f t) +
        (5 / 9 - 2 * z) * ((cutoff.val : ℝ) - (1 - (C.val : ℝ)) / 2) ≤ _
      rcases le_total (w.val : ℝ) (2 * ((cutoff.val : ℝ) - (1 - (C.val : ℝ)) / 2)) with ha | ha
      · nlinarith only [hzint, hsL, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz₁)
          (sub_nonpos.mpr ha)]
      · nlinarith only [hzint, hsR, mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr ha)]
    · refine ih right next hrest ?_ z (le_of_not_ge hz) hz₂
      rw [hnext]
      exact hintegral right.val hlr

/-- The checked rectangle chain bounds the integral envelope for `0 ≤ z ≤ 5/18`. -/
theorem bandsOKAt_sound {cutoff target lo C : NQ} {bands : List Band}
    (h : bandsOKAt cutoff target lo C (NQ.ofNat 0) (NQ.ofNat 0) bands = true)
    (hlo : (lo.val : ℝ) ≤ (cutoff.val : ℝ)) (hC : (C.val : ℝ) ≤ 1)
    (hp : (1 - (C.val : ℝ)) / 2 ≤ (cutoff.val : ℝ)) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 5 / 18) :
    ((cutoff.val : ℝ) - (lo.val : ℝ)) / 201 +
      (∫ t in (0 : ℝ)..z, ((cutoff.val : ℝ) - classRankStep 105 201 399 40 lo.val (1 - (C.val : ℝ)) t)) +
      (5 / 9 - 2 * z) * ((cutoff.val : ℝ) - (1 - (C.val : ℝ)) / 2) ≤ target.val := by
  apply bandsOKAt_sound_aux hlo hC hp bands _ _ h
  · simp [NQ.val_ofNat]
  · simpa [NQ.val_ofNat] using hz
  · exact hz'

/-- The integral envelope of Certificate 6.D at cutoff `11/26`. -/
theorem bandsOK_sound {lo C : NQ} {bands : List Band}
    (h : bandsOK lo C (NQ.ofNat 0) (NQ.ofNat 0) bands = true)
    (hlo : (lo.val : ℝ) ≤ 11 / 26) (hC : (C.val : ℝ) ≤ 1)
    (hp : (1 - (C.val : ℝ)) / 2 ≤ 11 / 26) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 5 / 18) :
    (11 / 26 - (lo.val : ℝ)) / 201 +
      (∫ t in (0 : ℝ)..z, (11 / 26 - classRankStep 105 201 399 40 lo.val (1 - (C.val : ℝ)) t)) +
      (5 / 9 - 2 * z) * (11 / 26 - (1 - (C.val : ℝ)) / 2) ≤ 37 / 364 := by
  have hs : (rankCutoff.val : ℝ) = 11 / 26 := by norm_num [rankCutoff, NQ.val, NQ.den]
  have hb : ((⟨37, 363⟩ : NQ).val : ℝ) = 37 / 364 := by norm_num [NQ.val, NQ.den]
  simpa only [hs, hb] using bandsOKAt_sound (cutoff := rankCutoff) (target := ⟨37, 363⟩)
    h (by simpa only [hs] using hlo) hC (by simpa only [hs] using hp) hz hz'

end Erdos361.Certificates.Cert6D
