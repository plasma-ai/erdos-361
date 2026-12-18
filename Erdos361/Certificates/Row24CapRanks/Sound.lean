module

public import Erdos361.Certificates.Row24CapRanks.Checker
public import Erdos361.UpperBound.General.RankBreakpoints
public import Erdos361.UpperBound.General.RankChoices
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Init.Data.List.Scan.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Soundness of the rank checkers of the row 24 pair cap

`rankOK_sound` and `bandsOK_sound` interpret the checks of `Checker` at a cutoff `s` and target
`t`. The proofs follow `Cert6D.indexOK_sound` and `Cert6D.bandsOK_sound` with `s` and `t`
in place of `11/26` and `37/364`.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos361.Certificates.Row24CapRanks

open Cert6D

private theorem rankLower_val (lo ell : NQ) (k : ℕ) :
    ((rankLower lo ell k).val : ℝ) = max (lo.val : ℝ) ((ell.val : ℝ) / k) := by
  rw [rankLower, NQ.val_max, NQ.val_divNat, Rat.cast_max, Rat.cast_div, Rat.cast_natCast]

private theorem charges_eq (lo ell : NQ) (i : Index) :
    charges lo ell i =
      i.arities.scanl (fun acc k => NQ.add acc (rankLower lo ell k)) (NQ.ofNat 0) := by
  have hscan (ks : List ℕ) (total : NQ) : scanCharges lo ell ks total =
      ks.scanl (fun acc k => NQ.add acc (rankLower lo ell k)) total := by
    induction ks generalizing total with
    | nil => simp [scanCharges]
    | cons k ks ih => simp [scanCharges, ih]
  exact hscan _ _

private theorem charges_step (lo ell : NQ) (i : Index) {m : ℕ} (hm : m + 1 ≤ i.arities.length) :
    ((charges lo ell i)[m + 1]?.getD (NQ.ofNat 0)) =
      NQ.add ((charges lo ell i)[m]?.getD (NQ.ofNat 0)) (rankLower lo ell (i.arity (m + 1))) := by
  have hget : m < i.arities.length := by omega
  have hprev : m < (charges lo ell i).length := by simp [charges_eq]; omega
  have hfirst := getElem?_pos (charges lo ell i) m hprev
  have hnext := getElem?_pos i.arities m hget
  simp only [charges_eq] at hfirst
  simp only [charges_eq, List.getElem?_succ_scanl, Index.arity, Nat.add_sub_cancel,
    hfirst, hnext, Option.bind_some, Option.map_some, Option.getD_some]

private theorem charges_val (lo ell : NQ) (i : Index) {r : ℕ} (hr : r ≤ i.arities.length) :
    (((charges lo ell i)[r]?.getD (NQ.ofNat 0)).val : ℝ) =
      ∑ j ∈ Finset.Icc 1 r, max (lo.val : ℝ) ((ell.val : ℝ) / (i.arity j : ℝ)) := by
  induction r with
  | zero => simp [charges_eq, NQ.val_ofNat]
  | succ r ih =>
    rw [charges_step lo ell i hr, NQ.val_add, Rat.cast_add, ih (by omega), rankLower_val,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1)]

private theorem ell_val (C : NQ) (hC : C.val ≤ 1) :
    ((NQ.tsub (NQ.ofNat 1) C).val : ℝ) = 1 - C.val := by
  rw [NQ.val_tsub, NQ.val_ofNat, Nat.cast_one, max_eq_left (sub_nonneg.mpr hC), Rat.cast_sub,
    Rat.cast_one]

/-- **The bounded-order envelope at a cutoff.** An index that passes `rankOK` at cutoff
`s` and target `t` bounds the envelope at every prefix size by `e t`. -/
theorem rankOK_sound {s t lo C : NQ} {i : Index} (h : rankOK s t lo C i = true) {ν : ℕ}
    (hν : ν ≤ rankCount i.e) :
    (s.val : ℝ) - lo.val + (∑ j ∈ Finset.Icc 1 (unpairedRankCount ν i.q0),
      ((s.val : ℝ) - max (lo.val : ℝ) ((1 - C.val) / (i.arity j : ℝ)))) +
      ((ν - unpairedRankCount ν i.q0 : ℕ) : ℝ) * ((s.val : ℝ) - max (lo.val : ℝ) ((1 - C.val) / 2))
        ≤ (i.e : ℝ) * t.val := by
  simp only [rankOK, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, NQ.le_iff, NQ.val_ofNat,
    Nat.cast_one] at h
  obtain ⟨⟨⟨hq, hlen⟩, hC⟩, h⟩ := h
  let r := unpairedRankCount ν i.q0
  have hr : r ≤ ν := min_le_left _ _
  have hr' : r ≤ i.arities.length := hlen ▸ hr.trans hν
  let ell := NQ.tsub (NQ.ofNat 1) C
  let charge := (charges lo ell i)[r]?.getD (NQ.ofNat 0)
  have hrlen : r < (charges lo ell i).length := by
    simp only [charges_eq, List.length_scanl]
    omega
  have hmem : (charge, r) ∈ (charges lo ell i).zipIdx := by
    apply List.mem_zipIdx_iff_getElem?.mpr
    dsimp only [charge]
    rw [getElem?_pos (charges lo ell i) r hrlen, Option.getD_some]
  have hrow := List.all_eq_true.mp h (charge, r) hmem
  have hqν : ν + 1 ≤ i.q0 := by omega
  have hrq : r ≤ i.q0 - ν - 1 := min_le_right _ _
  have hline : prefixOK s lo (NQ.nsmul i.e t) (rankLower lo ell 2) ν r charge = true := by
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
  have hcmp : ((NQ.nsmul (Nat.succ ν) s).val : ℝ) ≤
      ((NQ.add (NQ.add (NQ.add (NQ.nsmul i.e t) lo) ((charges lo ell i)[r]?.getD (NQ.ofNat 0)))
        (NQ.nsmul (ν - r) (rankLower lo ell 2))).val : ℝ) := by
    exact_mod_cast hline
  simp only [NQ.val_nsmul, NQ.val_add, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast,
    Nat.cast_succ, charges_val lo ell i hr', rankLower_val,
    show (ell.val : ℝ) = 1 - C.val from ell_val C hC] at hcmp
  change (s.val : ℝ) - lo.val + (∑ j ∈ Finset.Icc 1 r,
    ((s.val : ℝ) - max (lo.val : ℝ) ((1 - C.val) / (i.arity j : ℝ)))) +
    ((ν - r : ℕ) : ℝ) * ((s.val : ℝ) - max (lo.val : ℝ) ((1 - C.val) / 2)) ≤ (i.e : ℝ) * t.val
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
  simp only [Nat.add_sub_cancel, Nat.cast_sub hr] at hcmp ⊢
  linarith only [hcmp]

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
private theorem bandWidth_sound {s lo C x : NQ} {band : Band} {t : ℝ}
    (hC : (C.val : ℝ) ≤ 1) (hleft : (x.val : ℝ) ≤ t)
    (hband : (Nat.beq band.arity 0 || breakpointOK band.arity x) = true) :
    (s.val : ℝ) - classRankStep 105 201 399 40 lo.val (1 - (C.val : ℝ)) t ≤
      ((bandWidth s lo C band.arity).val : ℝ) := by
  let G := classRankStep 105 201 399 40 lo.val (1 - (C.val : ℝ)) t
  have ha : (lo.val : ℝ) ≤ G :=
    Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hrepeat : (1 - (C.val : ℝ)) / (band.arity : ℝ) ≤ G := by
    rcases (Bool.or_eq_true_iff.mp hband) with hzero | hcheck
    · rw [Nat.beq_eq.mp hzero, Nat.cast_zero, div_zero]
      exact (by exact_mod_cast lo.val_nonneg : (0 : ℝ) ≤ lo.val).trans ha
    · obtain ⟨hk, hx⟩ := breakpointOK_sound hcheck
      have hθ : (classRankBreakpoint 105 201 399 band.arity : ℝ) ≤ t :=
        (by exact_mod_cast hx : (classRankBreakpoint 105 201 399 band.arity : ℝ) ≤ x.val).trans
          hleft
      apply Finset.le_max' (rankStepCandidates 105 201 399 40 lo.val (1 - (C.val : ℝ)) t)
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hk, hθ⟩))
  unfold bandWidth
  simp only [NQ.val_tsub, NQ.val_max, NQ.val_divNat, NQ.val_ofNat, Rat.cast_max,
    Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_zero]
  rw [Nat.cast_one]
  rw [max_eq_left (sub_nonneg.mpr hC)]
  exact (sub_le_sub_left (max_le ha hrepeat) _).trans (le_max_left _ _)

/-- Interpret the kernel score at a point of the rank domain. -/
private theorem bandScore_val {s lo C z area : NQ}
    (hlo : (lo.val : ℝ) ≤ s.val) (hC : (C.val : ℝ) ≤ 1)
    (hp : (1 - (C.val : ℝ)) / 2 ≤ s.val) (hz : (z.val : ℝ) ≤ 5 / 18) :
    ((bandScore s lo C z area).val : ℝ) = ((s.val : ℝ) - lo.val) / 201 + area.val +
      (5 / 9 - 2 * (z.val : ℝ)) * ((s.val : ℝ) - (1 - (C.val : ℝ)) / 2) := by
  simp only [bandScore, NQ.val_add, NQ.val_divNat, NQ.val_tsub, NQ.val_mul, NQ.val_nsmul,
    NQ.val_ofNat, NQ.val_ofFrac _ (by decide : 0 < 9), Rat.cast_add, Rat.cast_div,
    Rat.cast_sub, Rat.cast_mul, Rat.cast_max, Rat.cast_zero]
  norm_num only [Nat.cast_one, Nat.cast_ofNat]
  rw [max_eq_left (sub_nonneg.mpr hlo), max_eq_left (sub_nonneg.mpr hC),
    max_eq_left (sub_nonneg.mpr hp), max_eq_left (by linarith : 0 ≤ (5 / 9 : ℝ) - 2 * z.val)]

/-- Certified real comparisons of the rank envelope over a chain of upper rectangles. -/
private theorem bandsOK_sound_aux {s t lo C : NQ}
    (hlo : (lo.val : ℝ) ≤ s.val) (hC : (C.val : ℝ) ≤ 1)
    (hp : (1 - (C.val : ℝ)) / 2 ≤ s.val) :
    ∀ (bands : List Band) (left area : NQ), bandsOK s t lo C left area bands = true →
    (∫ x in (0 : ℝ)..(left.val : ℝ),
      ((s.val : ℝ) - classRankStep 105 201 399 40 lo.val (1 - (C.val : ℝ)) x)) ≤ area.val →
    ∀ (z : ℝ), (left.val : ℝ) ≤ z → z ≤ 5 / 18 →
      ((s.val : ℝ) - lo.val) / 201 +
        (∫ x in (0 : ℝ)..z,
          ((s.val : ℝ) - classRankStep 105 201 399 40 lo.val (1 - (C.val : ℝ)) x)) +
        (5 / 9 - 2 * z) * ((s.val : ℝ) - (1 - (C.val : ℝ)) / 2) ≤ t.val := by
  intro bands
  induction bands with
  | nil =>
    intro left area h harea z hz₁ hz₂
    simp only [bandsOK, Bool.and_eq_true, NQ.le_iff] at h
    have hend : (rankEnd.val : ℝ) = 5 / 18 := by norm_num [rankEnd, NQ.val, NQ.den]
    have hlast : (5 / 18 : ℝ) ≤ left.val :=
      hend ▸ (by exact_mod_cast h.1.1 : (rankEnd.val : ℝ) ≤ left.val)
    have heq : z = (left.val : ℝ) := by linarith only [hlast, hz₁, hz₂]
    subst z
    have hs : ((bandScore s lo C left area).val : ℝ) ≤ (t.val : ℝ) := by exact_mod_cast h.2
    rw [bandScore_val hlo hC hp hz₂] at hs
    linarith only [harea, hs]
  | cons band bands ih =>
    intro left area h harea z hz₁ hz₂
    let right := band.right
    let w := bandWidth s lo C band.arity
    let next := NQ.add area (NQ.mul (NQ.tsub right left) w)
    let f (x : ℝ) := (s.val : ℝ) - classRankStep 105 201 399 40 lo.val (1 - (C.val : ℝ)) x
    have hf : Antitone f := fun _ _ hle =>
      sub_le_sub_left (classRankStep_monotone 105 201 399 40 _ _ hle) _
    simp only [bandsOK, Bool.and_eq_true, NQ.le_iff] at h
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
        (∫ x in (0 : ℝ)..y, f x) ≤ area.val + (y - (left.val : ℝ)) * w.val := by
      have hrect := intervalIntegral.integral_mono_on (μ := volume) hy hf.intervalIntegrable
        (intervalIntegrable_const (c := (w.val : ℝ)))
        (fun x hx => bandWidth_sound hC hx.1 ha)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hrect
      rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume) hf.intervalIntegrable
        hf.intervalIntegrable]
      exact add_le_add harea hrect
    by_cases hz : z ≤ (right.val : ℝ)
    · have hzint := hintegral z hz₁
      have hsL : ((bandScore s lo C left area).val : ℝ) ≤ (t.val : ℝ) := by
        exact_mod_cast hscoreL
      have hsR : ((bandScore s lo C right next).val : ℝ) ≤ (t.val : ℝ) := by
        exact_mod_cast hscoreR
      rw [bandScore_val hlo hC hp hL] at hsL
      rw [bandScore_val hlo hC hp hR, hnext] at hsR
      change ((s.val : ℝ) - lo.val) / 201 + (∫ x in (0 : ℝ)..z, f x) +
        (5 / 9 - 2 * z) * ((s.val : ℝ) - (1 - (C.val : ℝ)) / 2) ≤ _
      rcases le_total (w.val : ℝ) (2 * ((s.val : ℝ) - (1 - (C.val : ℝ)) / 2)) with ha | ha
      · nlinarith only [hzint, hsL, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz₁)
          (sub_nonpos.mpr ha)]
      · nlinarith only [hzint, hsR, mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr ha)]
    · refine ih right next hrest ?_ z (le_of_not_ge hz) hz₂
      rw [hnext]
      exact hintegral right.val hlr

/-- **The large-order envelope at a cutoff.** The checked rectangle chain bounds the
envelope at cutoff `s` by the target `t` on the entire normalized rank interval. -/
theorem bandsOK_sound {s t lo C : NQ} {bands : List Band}
    (h : bandsOK s t lo C (NQ.ofNat 0) (NQ.ofNat 0) bands = true)
    (hlo : (lo.val : ℝ) ≤ s.val) (hC : (C.val : ℝ) ≤ 1)
    (hp : (1 - (C.val : ℝ)) / 2 ≤ s.val) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 5 / 18) :
    ((s.val : ℝ) - lo.val) / 201 +
      (∫ x in (0 : ℝ)..z,
        ((s.val : ℝ) - classRankStep 105 201 399 40 lo.val (1 - (C.val : ℝ)) x)) +
      (5 / 9 - 2 * z) * ((s.val : ℝ) - (1 - (C.val : ℝ)) / 2) ≤ t.val := by
  apply bandsOK_sound_aux hlo hC hp bands _ _ h
  · simp [NQ.val_ofNat]
  · simpa [NQ.val_ofNat] using hz
  · exact hz'

end Erdos361.Certificates.Row24CapRanks
