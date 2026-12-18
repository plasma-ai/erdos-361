module

public import Erdos361.UpperBound.General.PhaseIntegral
public import Erdos361.UpperBound.General.PhaseRoundingFinite
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The rounding moment of the last window

Integrate the step function for each occupied site over the last period to obtain the finite
rounding estimate. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos361

/-- A step at `c` is nondecreasing in the cutoff. -/
private theorem indicatorIciOne_monotone (c : ℝ) :
    Monotone ((Ici c).indicator (fun _ => (1 : ℝ))) := by
  intro u v huv
  by_cases hu : c ≤ u
  · simp [indicator, hu, hu.trans huv]
  · by_cases hv : c ≤ v <;> simp [indicator, hu, hv]

/-- Only the portion of a window above the step contributes to its integral. -/
private theorem integral_indicator_Ici_one {l t c : ℝ} (hlt : l ≤ t) (hct : c ≤ t) :
    (∫ u in l..t, (Ici c).indicator (fun _ => (1 : ℝ)) u) = t - max l c := by
  calc
    _ = ∫ u in l..t, (Ioi c).indicator (fun _ => (1 : ℝ)) u := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [volume.ae_ne c] with u hu _
      have h : c ≤ u ↔ c < u := ⟨fun h => lt_of_le_of_ne h hu.symm, le_of_lt⟩
      simp [indicator, h]
    _ = ∫ _ in (max l c)..t, (1 : ℝ) := by
      rw [intervalIntegral.integral_of_le hlt,
        intervalIntegral.integral_of_le (max_le hlt hct),
        MeasureTheory.integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, inter_comm (Ioi c) (Ioc l t), Ioc_inter_Ioi]
    _ = _ := by simp [intervalIntegral.integral_const]

open Classical in
/-- The positive prefix plus its zero site is the sum of the site step functions. -/
private theorem scaledPrefix_eq_sum_indicators {S : AddSubmonoid ℕ} {n E : ℕ} {u : ℝ}
    (hn : 0 < n) (hu : u ≤ (E : ℝ) / n) :
    (n : ℝ) * prefixDensity S n u + (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) u =
      ∑ y ∈ ((Finset.range (E + 1)).filter (· ∈ S)),
        (Ici ((y : ℝ) / n)).indicator (fun _ => (1 : ℝ)) u := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let P := (Finset.range (E + 1)).filter (· ∈ S)
  let U := (Finset.Icc 1 ⌊u * n⌋₊).filter (· ∈ S)
  have hcut : ⌊u * n⌋₊ ≤ E := by
    simpa only [Nat.floor_natCast] using Nat.floor_le_floor ((le_div_iff₀ hn').mp hu)
  have hfilter : P.filter (fun y : ℕ => (y : ℝ) / n ≤ u) = if 0 ≤ u then insert 0 U else U := by
    ext y
    by_cases hy : y = 0
    · subst y
      by_cases h : 0 ≤ u <;> simp [P, U, h, S.zero_mem]
    · have hthr : (y : ℝ) / n ≤ u ↔ y ≤ ⌊u * n⌋₊ :=
        (div_le_iff₀ hn').trans (Nat.le_floor_iff' hy).symm
      have hmem : y ∈ P.filter (fun y : ℕ => (y : ℝ) / n ≤ u) ↔ y ∈ U := by
        simp only [P, U, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, hthr]
        constructor
        · rintro ⟨⟨_, hyS⟩, hyU⟩
          exact ⟨⟨Nat.pos_of_ne_zero hy, hyU⟩, hyS⟩
        · rintro ⟨⟨_, hyU⟩, hyS⟩
          exact ⟨⟨by omega, hyS⟩, hyU⟩
      rw [hmem]
      by_cases h : 0 ≤ u <;> simp [h, hy]
  have hUnot : 0 ∉ U := by simp [U]
  have hmul : (n : ℝ) * prefixDensity S n u = (U.card : ℝ) := by
    unfold prefixDensity
    change (n : ℝ) * ((U.card : ℝ) / n) = U.card
    rw [mul_comm, div_mul_cancel₀ _ hn'.ne']
  change _ = ∑ y ∈ P, (Ici ((y : ℝ) / n)).indicator (fun _ => (1 : ℝ)) u
  simp only [indicator, mem_Ici, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hmul, hfilter]
  by_cases h : 0 ≤ u <;> simp [h, Finset.card_insert_of_notMem hUnot]

open Classical in
/-- At an integer cutoff the integrated phase count is the sum of the fractions
of the last period that lie above each occupied site, including zero. -/
theorem phaseDensity_integral_at_natCutoff {S : AddSubmonoid ℕ} {n x E : ℕ}
    (hn : 0 < n) (hx : x ∈ S) (hx₀ : 0 < x) :
    (n : ℝ) * (∫ u in 0..((E : ℝ) / n), phaseDensity S n x u) =
      ∑ y ∈ ((Finset.range (E + 1)).filter (· ∈ S)),
        ((min x (E - y) : ℕ) : ℝ) / (x : ℝ) := by
  let P := (Finset.range (E + 1)).filter (· ∈ S)
  let t := (E : ℝ) / n
  let a := (x : ℝ) / n
  change (n : ℝ) * (∫ u in 0..t, phaseDensity S n x u) =
    ∑ y ∈ P, ((min x (E - y) : ℕ) : ℝ) / (x : ℝ)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx₀
  have ha : 0 < a := div_pos hx' hn'
  have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hn'.le
  have hlt : t - a ≤ t := sub_le_self _ ha.le
  have hF : Monotone (prefixDensity S n) := fun _ _ h => Shared.prefixDensity_mono S n h
  have hF' : IntervalIntegrable (fun u => (n : ℝ) * prefixDensity S n u) volume (t - a) t := by
    simpa only [Pi.smul_def, smul_eq_mul] using
      (hF.intervalIntegrable (μ := volume) (a := t - a) (b := t)).smul (n : ℝ)
  have hzero : t - max (t - a) 0 = min t a := by
    rcases le_total t a with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), sub_zero, min_eq_left h]
    · rw [max_eq_left (sub_nonneg.mpr h), sub_sub_cancel, min_eq_right h]
  have hsite (y : ℕ) (hy : y ∈ P) : (y : ℝ) / n ≤ t := by
    have hyE := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hyE) hn'.le
  calc
    _ = (∫ u in (t - a)..t,
        (n : ℝ) * prefixDensity S n u + (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) u) / a := by
      rw [intervalIntegral.integral_add hF' (indicatorIciOne_monotone 0).intervalIntegrable,
        intervalIntegral.integral_const_mul, integral_indicator_Ici_one hlt ht, hzero,
        phaseDensity_integral_eq hn hx hx₀ ht]
      dsimp [a]
      field_simp [hn'.ne', hx'.ne']
    _ = (∫ u in (t - a)..t,
        ∑ y ∈ P, (Ici ((y : ℝ) / n)).indicator (fun _ => (1 : ℝ)) u) / a := by
      congr 1
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hlt] at hu
      exact scaledPrefix_eq_sum_indicators hn hu.2
    _ = ∑ y ∈ P, ((min x (E - y) : ℕ) : ℝ) / (x : ℝ) := by
      have hint : ∀ y ∈ P,
          IntervalIntegrable ((Ici ((y : ℝ) / n)).indicator (fun _ => (1 : ℝ)))
            volume (t - a) t := fun y _ => (indicatorIciOne_monotone ((y : ℝ) / n)).intervalIntegrable
      rw [intervalIntegral.integral_finsetSum hint, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro y hy
      have hyE := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)
      rw [integral_indicator_Ici_one hlt (hsite y hy)]
      by_cases h : y + x ≤ E
      · have h' : (y : ℝ) + x ≤ E := by exact_mod_cast h
        have hb : (y : ℝ) / n ≤ t - a := by
          simpa only [add_div, le_sub_iff_add_le, t, a] using
            div_le_div_of_nonneg_right h' hn'.le
        rw [max_eq_left hb, sub_sub_cancel, min_eq_left (by omega), div_self ha.ne',
          div_self hx'.ne']
      · have h' : (E : ℝ) ≤ (y : ℝ) + x := by
          exact_mod_cast (show E ≤ y + x by omega)
        have hb : t - a ≤ (y : ℝ) / n := by
          simpa only [add_div, sub_le_iff_le_add, t, a, add_comm] using
            div_le_div_of_nonneg_right h' hn'.le
        rw [max_eq_right hb, min_eq_right (by omega), Nat.cast_sub hyE]
        dsimp [t, a]
        field_simp [hn'.ne', hx'.ne']

/-- The scaled prefix minus its phase integral is the total rounding weight
of the offsets in the last window, minus the contribution of zero. -/
theorem phaseDensity_offset_moment {S : AddSubmonoid ℕ} {n x E : ℕ}
    (hn : 0 < n) (hx : x ∈ S) (hx₀ : 0 < x) :
    let t := (E : ℝ) / n
    let A := lastWindowOffsets S x E
    (n : ℝ) * (prefixDensity S n t - ∫ u in 0..t, phaseDensity S n x u) =
      (A.card : ℝ) - (∑ p ∈ A, (p : ℝ)) / (x : ℝ) - 1 := by
  classical
  intro t A
  let P := (Finset.range (E + 1)).filter (· ∈ S)
  let W := (lastWindow x E).filter (· ∈ S)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx₀
  have hcut : ⌊t * n⌋₊ = E := by
    rw [show t * n = (E : ℝ) by dsimp [t]; exact div_mul_cancel₀ _ hn'.ne', Nat.floor_natCast]
  have hP : P = insert 0 ((Finset.Icc 1 E).filter (· ∈ S)) := by
    ext y
    by_cases hy : y = 0
    · subst y
      simp [P, S.zero_mem]
    · simp only [P, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Finset.mem_insert, hy,
        false_or]
      constructor
      · rintro ⟨hyE, hyS⟩
        exact ⟨⟨Nat.pos_of_ne_zero hy, by omega⟩, hyS⟩
      · rintro ⟨⟨_, hyE⟩, hyS⟩
        exact ⟨by omega, hyS⟩
  have hnF : (n : ℝ) * prefixDensity S n t = (P.card : ℝ) - 1 := by
    unfold prefixDensity
    rw [hcut, mul_comm, div_mul_cancel₀ _ hn'.ne', hP,
      Finset.card_insert_of_notMem (by simp), Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rfl
  have hW : W = P.filter (fun y => E < y + x) := by
    ext y
    simp [W, P, lastWindow, and_comm, and_assoc, and_left_comm]
  have hinj : Set.InjOn (fun y : ℕ => E - y) W := by
    intro u hu v hv heq
    have huE := (Shared.mem_lastWindow.mp (Finset.mem_filter.mp hu).1).1
    have hvE := (Shared.mem_lastWindow.mp (Finset.mem_filter.mp hv).1).1
    change E - u = E - v at heq
    omega
  rw [mul_sub, hnF, phaseDensity_integral_at_natCutoff hn hx hx₀]
  change (P.card : ℝ) - 1 - (∑ y ∈ P, ((min x (E - y) : ℕ) : ℝ) / (x : ℝ)) = _
  calc
    _ = (∑ y ∈ P, (1 - ((min x (E - y) : ℕ) : ℝ) / (x : ℝ))) - 1 := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      ring
    _ = (∑ y ∈ W, (1 - ((E - y : ℕ) : ℝ) / (x : ℝ))) - 1 := by
      congr 1
      rw [hW]
      conv_rhs => rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y hy
      by_cases hy' : E < y + x
      · rw [ite_eq_left hy', min_eq_right (by omega)]
      · rw [ite_eq_right hy', min_eq_left (by omega), div_self hx'.ne', sub_self]
    _ = (∑ p ∈ A, (1 - (p : ℝ) / (x : ℝ))) - 1 := by
      change _ = (∑ p ∈ W.image (fun y => E - y), (1 - (p : ℝ) / (x : ℝ))) - 1
      rw [Finset.sum_image hinj]
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_div]; simp [nsmul_eq_mul]

/-- Finite phase rounding at any nonnegative cutoff with a positive actual period and the
reflected-pair budget. -/
theorem phaseDensity_finite_rounding {S : AddSubmonoid ℕ} {n x : ℕ} {s : ℝ}
    (hn : 0 < n) (hx : x ∈ S) (hx₀ : 0 < x) (hs : 0 ≤ s) (hmiss : n ∉ S)
    (hbudget : 2 * ⌊s * n⌋₊ + 1 ≤ n + x) :
    let q := phaseDensity S n x s
    let θ := (targetPhaseOffset n x ⌊s * n⌋₊ : ℝ) / (x : ℝ)
    let I := ∫ u in 0..s, phaseDensity S n x u
    q ≤ 1 / 2 ∧ prefixDensity S n s ≤ I + (x : ℝ) / n * phaseRounding q θ ∧
      I + (x : ℝ) / n * phaseRounding q θ ≤ I + 3 * (x : ℝ) / (8 * n) := by
  intro q θ I
  let E := ⌊s * n⌋₊
  let t := (E : ℝ) / n
  let A := lastWindowOffsets S x E
  let h := targetPhaseOffset n x E
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx₀
  have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hn'.le
  have hts : t ≤ s := (div_le_iff₀ hn').mpr (Nat.floor_le (mul_nonneg hs hn'.le))
  have hcut : ⌊t * n⌋₊ = E := by
    rw [show t * n = (E : ℝ) by dsimp [t]; exact div_mul_cancel₀ _ hn'.ne', Nat.floor_natCast]
  have hF : prefixDensity S n t = prefixDensity S n s := by simp only [prefixDensity, hcut, E]
  have hnI : (∫ u in 0..t, phaseDensity S n x u) ≤ I := by
    have hm := phaseDensity_monotone S n x
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := 0) (b := t) (c := s) hm.intervalIntegrable hm.intervalIntegrable
    have hp : 0 ≤ ∫ u in t..s, phaseDensity S n x u :=
      intervalIntegral.integral_nonneg hts fun u _ =>
        div_nonneg (Nat.cast_nonneg _) hx'.le
    change _ ≤ ∫ u in 0..s, phaseDensity S n x u
    linarith only [hadd, hp]
  have hinputs := lastWindowOffsets_omission hmiss hx hx₀ hbudget
  obtain ⟨hcard, hgrid⟩ := reflectedGrid_rounding hx₀ (targetPhaseOffset_lt hx₀) A
    hinputs.1 hinputs.2
  have hqeq : (A.card : ℝ) / (x : ℝ) = q := by
    rw [lastWindowOffsets_card hx hx₀]
    rfl
  have hq : q ∈ Icc 0 (1 / 2) := by
    rw [← hqeq]
    refine ⟨div_nonneg (Nat.cast_nonneg _) hx'.le, (div_le_iff₀ hx').mpr ?_⟩
    have hcard' : (2 : ℝ) * A.card ≤ x := by exact_mod_cast hcard
    linarith only [hcard']
  have hθ : θ ∈ Icc 0 1 := by
    change (h : ℝ) / (x : ℝ) ∈ Icc 0 1
    refine ⟨div_nonneg (Nat.cast_nonneg _) hx'.le, (div_le_one hx').mpr ?_⟩
    exact_mod_cast (targetPhaseOffset_lt (n := n) (E := E) hx₀).le
  have hm := phaseDensity_offset_moment (E := E) hn hx hx₀
  rw [hqeq] at hgrid
  have hscaled : (n : ℝ) * (prefixDensity S n t - ∫ u in 0..t, phaseDensity S n x u) ≤
      (x : ℝ) * phaseRounding q θ := by
    change (n : ℝ) * (prefixDensity S n t - ∫ u in 0..t, phaseDensity S n x u) =
      (A.card : ℝ) - (∑ p ∈ A, (p : ℝ)) / (x : ℝ) - 1 at hm
    change (A.card : ℝ) - (∑ p ∈ A, (p : ℝ)) / (x : ℝ) ≤
      (x : ℝ) * phaseRounding q θ + 1 / 2 at hgrid
    linarith only [hm, hgrid]
  have hscaled' : prefixDensity S n t - (∫ u in 0..t, phaseDensity S n x u) ≤
      (x : ℝ) / n * phaseRounding q θ := by
    apply (mul_le_mul_iff_right₀ hn').mp
    have hscale : (n : ℝ) * ((x : ℝ) / n) = x := by
      rw [mul_comm, div_mul_cancel₀ _ hn'.ne']
    rwa [← mul_assoc, hscale]
  refine ⟨hq.2, by linarith only [hF, hnI, hscaled'], ?_⟩
  have hcap := mul_le_mul_of_nonneg_left (phaseRounding_mem_Icc hq hθ).2 (div_nonneg hx'.le hn'.le)
  have heq : (x : ℝ) / n * (3 / 8) = 3 * (x : ℝ) / (8 * n) := by
    field_simp [hn'.ne']
  rw [heq] at hcap
  linarith only [hcap]

end Erdos361
