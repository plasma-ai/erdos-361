module

public import Erdos361.UpperBound.Rows.Row26.LeftRectangleLow
import Erdos361.Certificates.Row26Left.RectangleUpperData
import Erdos361.UpperBound.Rows.Row26.LeftSevenfold
import Erdos361.UpperBound.Rows.Row26.RectangleTripled
import Erdos361.UpperBound.Rows.T5b.Lev
import Erdos361.UpperBound.Rows.T5b.Reverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The two higher bands of left Apéry rectangles -/

@[expose] public section

open Filter

namespace Erdos361.Row26

open Shared Certificates Certificates.MovingCells
open Certificates.Row26Left.RectangleLow (Geometry Rule)
open Certificates.Row26Left.RectangleUpper

private def strength (i : Fin 4) : TripledStrength :=
  ![.full, .nineTenths, .fourFifths, .threeQuarters] i

private theorem rate_eq (i : Fin 4) : (strength i).rate = rate i := by fin_cases i <;> rfl
private theorem width_eq (i : Fin 4) : (strength i).width = width i := by fin_cases i <;> rfl

private theorem upper_row {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {B : Geometry} {kind : UpperRule} {r : Row} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 7 / 23) (haL : 7 / 250 ≤ a) (haR : a ≤ 39 / 1000)
    (hex : bound s < P s) (hsl : (B.s0.val : ℝ) ≤ s) (hsr : s ≤ B.s1.val)
    (hal : (B.a0.val : ℝ) ≤ a) (har : a ≤ B.a1.val) (hreach : s ≤ ((B.bins : ℝ) + 1) * a)
    (hok : upperRowOK B (kind, r) = true) :
    ∑ i ∈ Finset.range B.bins, coeff r i * windowMass P a (s - i * a) ≤ rectangleCost B r s a := by
  obtain ⟨hkind, hrows⟩ := Bool.and_eq_true_iff.mp hok
  simp only [decide_eq_true_eq] at hrows
  obtain ⟨hp, hn, c00, c01, c10, c11⟩ := hrows
  change r.pos = positiveUpper B.bins kind at hp
  change r.neg = negativeUpper kind at hn
  have c00' : (r.cost00.val : ℝ) = upperCap kind B.s0.val B.a0.val := by exact_mod_cast c00
  have c01' : (r.cost01.val : ℝ) = upperCap kind B.s0.val B.a1.val := by exact_mod_cast c01
  have c10' : (r.cost10.val : ℝ) = upperCap kind B.s1.val B.a0.val := by exact_mod_cast c10
  have c11' : (r.cost11.val : ℝ) = upperCap kind B.s1.val B.a1.val := by exact_mod_cast c11
  have pay (p q c : ℝ) (hcap : ∀ x y : ℚ, p * x + q * y + c ≤ (upperCap kind x y : ℝ)) :
      p * s + q * a + c ≤ rectangleCost B r s a :=
    affine_cost hsl hsr hal har
      (by simpa only [c00'] using hcap B.s0.val B.a0.val)
      (by simpa only [c01'] using hcap B.s0.val B.a1.val)
      (by simpa only [c10'] using hcap B.s1.val B.a0.val)
      (by simpa only [c11'] using hcap B.s1.val B.a1.val)
  have ha : 0 < a := by linarith only [haL]
  have haMax : a ≤ 1 / 25 := haR.trans (by norm_num)
  have hsMax : s ≤ 11 / 36 := hs₁.trans (by norm_num)
  let m (i : ℕ) := windowMass P a (s - (i : ℝ) * a)
  change ∑ i ∈ Finset.range B.bins, coeff r i * m i ≤ rectangleCost B r s a
  cases kind with
  | base rule =>
    refine rectangle_base_row (kind := rule) hP hclass hs₀ hs₁ (by linarith only [haL]) haR
      ?_ hex hsl hsr hal har hreach hok
    · intro u v hu hus hv hvs hb
      have hweak : (359 / 1000 : ℝ) * a ≤ 48 / 133 * a :=
        mul_le_mul_of_nonneg_right (by norm_num) ha.le
      rcases le_total u v with huv | hvu
      · have hm := ratedTripledGate (g := .full) hP hclass hs₀ hsMax haL haMax hex hu huv hvs hb (Or.inl rfl)
        exact (show _ ≤ (359 / 1000 : ℝ) * a by simpa [TripledStrength.rate] using hm).trans hweak
      · rw [add_comm]
        have hm := ratedTripledGate (g := .full) hP hclass hs₀ hsMax haL haMax hex hv hvu hus
          (by linarith only [hb]) (Or.inl rfl)
        exact (show _ ≤ (359 / 1000 : ℝ) * a by simpa [TripledStrength.rate] using hm).trans hweak
  | tripled i j g =>
    obtain ⟨hij, hj, hshort⟩ : i ≤ j ∧ j < B.bins ∧
        (g.val = 0 ∨ B.s1.val ≤ ((j : ℚ) + 1 + width g) * B.a0.val) := of_decide_eq_true hkind
    have hsmall : strength g = .full ∨ s - (j : ℝ) * a ≤ (1 + (width g : ℝ)) * a := by
      rcases hshort with hg | hg
      · left
        have hz : g = 0 := Fin.ext hg
        subst g
        rfl
      · right
        have h : (B.s1.val : ℝ) ≤ ((j : ℝ) + 1 + (width g : ℝ)) * B.a0.val := by exact_mod_cast hg
        have hg₀ : 0 ≤ ((j : ℝ) + 1 + (width g : ℝ)) := by fin_cases g <;> norm_num [width] <;> positivity
        have hm := mul_le_mul_of_nonneg_left hal hg₀
        linarith only [h, hm, hsr]
    have h := ratedTripledRow (g := strength g) hP hclass hs₀ hsMax haL haMax hex hij
      (by simpa only [width_eq] using hsmall)
    rw [rate_eq] at h
    have hgap : s - (i : ℝ) * a + (s - (j : ℝ) * a) - (1 + a) / 3 =
        2 * s - 1 / 3 - ((i : ℝ) + j + 1 / 3) * a := by ring
    rw [hgap] at h
    let ρ : ℝ := rate g
    let loss : ℝ := if i = j then 1 else 1 / 2
    have hloss : 0 ≤ loss := by dsimp [loss]; split <;> norm_num
    have hcapR (x y : ℚ) : (upperCap (.tripled i j g) x y : ℝ) =
        ρ * y + loss * max 0 (2 * x - 1 / 3 - ((i : ℝ) + j + 1 / 3) * y) := by
      simp only [upperCap, Rat.cast_add, Rat.cast_mul, Rat.cast_max, Rat.cast_sub, Rat.cast_div,
        Rat.cast_natCast, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, apply_ite, ρ, loss]
    have hL : ρ * a ≤ rectangleCost B r s a := by
      have H := pay 0 ρ 0 (fun x y => by
        rw [hcapR, zero_mul, zero_add, add_zero]
        exact le_add_of_nonneg_right (mul_nonneg hloss (le_max_left _ _)))
      simpa using H
    have hR : ρ * a + loss * (2 * s - 1 / 3 - ((i : ℝ) + j + 1 / 3) * a) ≤ rectangleCost B r s a := by
      have H := pay (2 * loss) (ρ - loss * ((i : ℝ) + j + 1 / 3)) (-(loss * (1 / 3)))
        (fun x y => by
          rw [hcapR]
          have h := mul_le_mul_of_nonneg_left
            (le_max_right (0 : ℝ) (2 * x - 1 / 3 - ((i : ℝ) + j + 1 / 3) * y)) hloss
          linarith only [h])
      linarith only [H]
    have hcharge : ∀ x : ℝ, max 0 x / (if i = j then (1 : ℝ) else 2) = loss * max 0 x := by
      intro x
      by_cases hx : i = j
      · simp [loss, hx]
      · simp [loss, hx]
        ring
    rw [hcharge, mul_max_of_nonneg _ _ hloss, mul_zero, add_max, add_zero] at h
    simpa only [coeff, hp, hn, positiveUpper, negativeUpper, List.count_nil, Nat.cast_zero,
      sub_zero, pair_count, hj, hij.trans_lt hj, ite_true, m, ρ] using h.trans (max_le hL hR)
  | seven i =>
    obtain ⟨hi, hbudget, hcase⟩ : i < B.bins ∧ 7 * (B.s1.val - i * B.a0.val) ≤ 1 + B.a0.val ∧
        ((i = 6 ∧ B.a1.val ≤ 29 / 1000) ∨ (4 ≤ i ∧ 77 / 2000 ≤ B.a0.val)) := of_decide_eq_true hkind
    have hbud : 7 * ((B.s1.val : ℝ) - i * B.a0.val) ≤ 1 + B.a0.val := by exact_mod_cast hbudget
    have hmul := mul_le_mul_of_nonneg_left hal (Nat.cast_nonneg (α := ℝ) i)
    have hb : 7 * (s - (i : ℝ) * a) ≤ 1 + a := by linarith only [hbud, hmul, hal, hsr]
    have hex' : 3 / 55 < P (7 / 23) := by
      have hm := profile_monotone hP.toIsProfile hs₁
      unfold bound at hex
      linarith only [hs₀, hex, hm]
    have hm : m i ≤ 4 / 25 * a := by
      by_cases ht : 0 ≤ s - (i : ℝ) * a
      · rcases hcase with ⟨rfl, h29⟩ | ⟨hi₀, ha₀⟩
        · have h29' : (B.a1.val : ℝ) ≤ 29 / 1000 := by
            simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h29
          exact sevenWindowEarly hP hclass haL (har.trans h29') hex' ht
            (by norm_num; linarith only [haL, hs₁]) hb
        · have hi₀' : (4 : ℝ) ≤ i := by exact_mod_cast hi₀
          have ha₀' : (77 / 2000 : ℝ) ≤ B.a0.val := by
            simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr ha₀
          have hA := ha₀'.trans hal
          exact sevenWindowFourth hP hclass hA haMax hex' ht
            (by nlinarith only [hs₁, hA, mul_le_mul_of_nonneg_right hi₀' ha.le]) hb
      · have ht' := le_of_not_ge ht
        dsimp [m, windowMass]
        rw [profile_of_nonpos hP.toIsProfile ht', profile_of_nonpos hP.toIsProfile (by linarith), sub_self]
        linarith
    have hcap : 4 / 25 * a ≤ rectangleCost B r s a := by
      simpa using pay 0 (4 / 25) 0 (fun x y => by
        norm_num [upperCap, Rat.cast_div, Rat.cast_mul])
    simpa only [coeff, hp, hn, positiveUpper, negativeUpper, List.count_nil, Nat.cast_zero,
      sub_zero, single_count, hi, ite_true] using hm.trans hcap
  | donor i cap horizon =>
    simp only [upperRuleOK, Bool.and_eq_true, decide_eq_true_eq] at hkind
    obtain ⟨⟨hExtra, hSteps⟩, hi, hhoriz, htop⟩ := hkind
    have hh : (1 : ℝ) ≤ ((horizon : ℝ) + 1) * B.a0.val := by exact_mod_cast hhoriz
    have htop' : (i : ℝ) * B.a1.val ≤ B.s1.val := by exact_mod_cast htop
    have himul := mul_le_mul_of_nonneg_left har (Nat.cast_nonneg (α := ℝ) i)
    have h := T5b.levScore (B := donorBox B i cap horizon) hExtra
      (fun d hd => List.all_eq_true.mp hSteps d hd) hh rfl hP (hclass.mono fun _ h => h.1)
      hsl hsr hal har (by simp [donorBox])
      (by
        norm_num [donorBox, LevBranches.Box.top, SQ.val_ofNQ, SQ.val_ofNat, SQ.val_negate]
        linarith only [htop', himul]) (by simp [donorBox])
    have hP' : P (s - i * a) ≤ (cap.val : ℝ) := by
      norm_num [donorBox, LevBranches.Box.top, SQ.val_ofNQ, SQ.val_ofNat, SQ.val_negate] at h
      exact (profile_monotone hP.toIsProfile (by linarith only [hsr])).trans h
    have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (s - B.bins * a)
      (by linarith only [hreach])
    have hcap : (cap.val : ℝ) ≤ rectangleCost B r s a := by
      simpa using pay 0 0 cap.val (fun x y => by simp [upperCap])
    simp only [coeff, hp, hn, positiveUpper, negativeUpper, List.count_nil, Nat.cast_zero, sub_zero]
    rw [suffix_count m B.bins i hi, Finset.sum_Ico_eq_sub _ hi]
    dsimp [m]
    rw [sum_windowMass_range, sum_windowMass_range, hzero]
    linarith only [hP', hcap]

/-- The stronger unrestricted tripled cap gives the shifted allocation at the higher scales. -/
theorem ratedShiftedAllocation {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 11 / 36) (ha₀ : 7 / 250 ≤ a) (ha₁ : a ≤ 1 / 25)
    (hex : bound s < P s) :
    P s ≤ min ((⌊s / a⌋₊ + 1) * (359 / 2000) * a)
      (⌊s / a⌋₊ * (359 / 2000) * a + max 0 (s - 1 / 6 - (3 * ⌊s / a⌋₊ - 2) * a / 6)) := by
  have ha : 0 < a := by linarith only [ha₀]
  have hs : 0 ≤ s := by linarith only [hs₀]
  let K : ℕ := ⌊s / a⌋₊
  have hKs : (K : ℝ) * a ≤ s := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hs ha.le))
  have hsK : s < ((K : ℝ) + 1) * a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (s / a))
  have hpair (c : ℝ) (hcs : c ≤ s) (t v : ℝ) (ht : 0 ≤ t) (hv : 0 ≤ v) (htc : t ≤ c) (hvc : v ≤ c)
      (hb : 3 * (t + v) ≤ 1 + a) : windowMass P a t + windowMass P a v ≤ 359 / 1000 * a := by
    rcases le_total t v with ht' | hv'
    · simpa [TripledStrength.rate] using ratedTripledGate (g := .full) hP hclass hs₀ hs₁ ha₀ ha₁
        hex ht ht' (hvc.trans hcs) hb (Or.inl rfl)
    · rw [add_comm]
      simpa [TripledStrength.rate] using ratedTripledGate (g := .full) hP hclass hs₀ hs₁ ha₀ ha₁
        hex hv hv' (htc.trans hcs) (by linarith only [hb]) (Or.inl rfl)
  refine le_min ?_ ?_
  · have h := T5b.profile_le_of_reversePairs (K := K + 1) hP (by push_cast; linarith)
      (T5b.reversePairs_of_gate (Q := fun T => 3 * T ≤ 1 + a) ha.le (by push_cast; linarith)
        (by push_cast; linarith) (hpair s le_rfl))
    push_cast at h
    linarith
  · let d := max 0 (s - 1 / 6 - (3 * K - 2) * a / 6)
    have hd₀ : 0 ≤ d := le_max_left _ _
    have hd : s - 1 / 6 - (3 * K - 2) * a / 6 ≤ d := le_max_right _ _
    have hds : d ≤ s - ((K : ℝ) - 1) * a := max_le (by linarith) (by linarith)
    have h := T5b.profile_le_of_reversePairs (K := K) hP (by linarith)
      (T5b.reversePairs_of_gate (Q := fun T => 3 * T ≤ 1 + a) ha.le (by linarith) (by linarith)
        (hpair (s - d) (by linarith)))
    have hsub := profile_sub_le hP.toIsProfile (show s - d ≤ s by linarith)
    linarith

/-- The two higher Apéry bands cover from `7/250` through `39/1000`. -/
theorem leftRectanglesUpper {s : ℝ} (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 7 / 23) :
    ScaledPrefixBound 4620 s (bound s) (7 / 250) (39 / 1000) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ haL haR hex => ?_
  have ha : 0 < a := by linarith only [haL]
  have hs₀' : ((NQ.ofFrac 133 440).val : ℝ) ≤ s := by simpa [NQ.val_ofFrac] using hs₀
  have hs₁' : s ≤ ((NQ.ofFrac 7 23).val : ℝ) := by simpa [NQ.val_ofFrac] using hs₁
  obtain ⟨cut, hcut, hc₀, hc₁⟩ := cutoffCover_sound hs₁' _ (NQ.ofFrac 133 440) hs₀'
    (by norm_num [NQ.val_ofFrac]) cover_ok
  obtain ⟨slab, hslab, rfl⟩ := List.mem_map.mp hcut
  obtain ⟨hchecks, hcover⟩ := Bool.and_eq_true_iff.mp (slabs_ok slab hslab)
  have haL' : ((NQ.ofFrac 7 250).val : ℝ) ≤ a := by simpa [NQ.val_ofFrac] using haL
  have haR' : a ≤ ((NQ.ofFrac 39 1000).val : ℝ) := by simpa [NQ.val_ofFrac] using haR
  obtain ⟨c, hcmem, hsl, hsr, hal, har⟩ := scaleCover_sound hc₀ hc₁ haR' _
    (NQ.ofFrac 7 250) haL' (by norm_num [NQ.val_ofFrac]) hcover
  obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hcmem
  have hw := List.all_eq_true.mp hchecks W hW
  change (W.box.s0.val : ℝ) ≤ s at hsl
  change s ≤ (W.box.s1.val : ℝ) at hsr
  change (W.box.a0.val : ℝ) ≤ a at hal
  change a ≤ (W.box.a1.val : ℝ) at har
  apply hex.not_ge
  cases hplan : W.plan with
  | shifted =>
    have h := ratedShiftedAllocation hP hclass hs₀ (hs₁.trans (by norm_num)) haL (haR.trans (by norm_num)) hex
    have hshift := rectangle_shifted (θ := 359 / 2000) (by norm_num) (by norm_num)
      hs₀ hs₁ (by linarith only [haL]) haR hsl hsr hal har (by simpa only [UpperWitness.ok, hplan] using hw)
    exact h.trans (by simpa [Rat.cast_div] using hshift)
  | dual rows =>
    simp only [UpperWitness.ok, hplan, Bool.and_eq_true] at hw
    let c := W.box.cell (rows.map Prod.snd)
    have hcap : s ≤ ((W.box.bins : ℝ) + 1) * a :=
      hsr.trans ((cellOK_reach hw.2).trans (mul_le_mul_of_nonneg_left hal (by positivity)))
    have hb : P s ≤ c.slope.val * s + c.intercept.val :=
      T5b.profile_le_of_cell hP ha hw.2 hsl hsr hal har fun r hr => by
        obtain ⟨rw, hrw, rfl⟩ := List.mem_map.mp hr
        exact upper_row hP hclass hs₀ hs₁ haL haR hex hsl hsr hal har hcap
          (List.all_eq_true.mp hw.1 rw hrw)
    norm_num [c, Geometry.cell, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] at hb
    unfold bound
    linarith only [hb]

end Erdos361.Row26
