module

public import Erdos361.UpperBound.Anchors.A15.HighFourthProfile
public import Erdos361.UpperBound.Anchors.A15.HighGrowthPacking
public import Erdos361.UpperBound.Anchors.A15.Statement

import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The fourth high strip from actual doubled growth -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.A15

open Shared Row20 Certificates.A15Powers

/-- Passing the exact occupied-label count to the profile keeps the physical prefix width. -/
theorem growth_prefix_limit {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {x T : ℕ → ℕ} {a t : ℝ} {e : ℕ} {Q : Finset (ZMod e)} (hP : StandingProfile U S P a)
    (hx : IsActualPeriod U S x a) (hmin : ∀ n, x n = leastPositive (S n))
    (hat : a < t)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hQ : ∀ᶠ n : ℕ in U, e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = Q) :
    (e : ℝ) * P t ≤ (Q.card : ℝ) * (t - a) := by
  have hprofile := profileAlongCutoffs U S P hP.toIsProfile T t hT
  have hdiff := hT.sub hx.tendsto
  have hconst : Tendsto (fun n : ℕ => (e : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hP.le_atTop
  have rlim := ((hdiff.add hconst).const_mul (Q.card : ℝ))
  rw [add_zero] at rlim
  apply le_of_tendsto_of_tendsto (hprofile.const_mul (e : ℝ)) rlim
  filter_upwards [hQ, hdiff.eventually (lt_mem_nhds (sub_pos.mpr hat)),
    hP.le_atTop (eventually_gt_atTop 0)] with n hn hlt hn₀
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hxT : x n ≤ T n := by
    have h := ((div_lt_div_iff_of_pos_right hn').mp (sub_pos.mp hlt)).le
    exact_mod_cast h
  have h := growth_prefix_count hn.1 (hmin n) hxT
  dsimp only at h
  rw [hn.2] at h
  simpa only [← mul_div_assoc, ← sub_div, ← add_div] using
    div_le_div_of_nonneg_right h hn'.le

/-- The larger-growth fourth strip needs only the doubled cap.
All bounded orders fall under a rank estimate or the checked order-thirteen widths. -/
theorem highFourthBound (hdouble : DoubledGate) :
    ScaledPrefixBound 420 anchor benchmark (921 / 15400) (1223 / 20020) := by
  apply scaledPrefixBound_of_profiles
  intro U S P a hP hclass _ hal har hex
  let x := fun n => leastPositive (S n)
  let t (i : ℕ) := anchor - (i : ℝ) * a
  let z (i : ℕ) := windowMass P a (t i)
  have ha : 0 < a := (by norm_num : (0 : ℝ) < 921 / 15400).trans_le hal
  have hmin : (27 / 1000 : ℝ) ≤ a := (by norm_num : (27 / 1000 : ℝ) ≤ 921 / 15400).trans hal
  have hx : IsActualPeriod U S x a := Row2.minimumPeriod hP (hclass.mono fun _ hn => hn.2) ha
  have htop (i : ℕ) : t i ≤ anchor := sub_le_self _ (mul_nonneg (Nat.cast_nonneg i) ha.le)
  have hlo (i : ℕ) (hi : i ≤ 3) : 0 ≤ t i := by
    have hi' : (i : ℝ) ≤ 3 := by exact_mod_cast hi
    have hm := mul_le_mul_of_nonneg_right hi' ha.le
    norm_num [t, anchor]
    linarith only [hm, har]
  have hpair : z 0 + z 2 ≤ a / 2 :=
    hdouble U S P a hP hclass hex hmin (t 0) (t 2) (hlo 0 (by decide)) (htop 0)
      (hlo 2 (by decide)) (htop 2) (by norm_num [t, anchor]; linarith only [hal])
  have hdiag : z 1 ≤ a / 4 := by
    have h := hdouble U S P a hP hclass hex hmin (t 1) (t 1) (hlo 1 (by decide)) (htop 1)
      (hlo 1 (by decide)) (htop 1) (by norm_num [t, anchor]; linarith only [hal])
    change z 1 + z 1 ≤ a / 2 at h
    linarith only [h]
  have htotal : P anchor = z 0 + z 1 + z 2 + P (t 3) := by
    have hstep (i : ℕ) : t i - a = t (i + 1) := by dsimp [t]; push_cast; ring
    simp only [z, windowMass, hstep]
    simp [t]
  have hplain : P anchor ≤ 3 / 4 * a + P (t 3) := by linarith only [htotal, hpair, hdiag]
  have ht : a < t 3 := by norm_num [t, anchor]; linarith only [har]
  have hmatch : z 3 = P (t 3) := by
    unfold z windowMass
    have hbottom : t 3 - a ≤ a := by norm_num [t, anchor]; linarith only [hal]
    rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale (t 3 - a) hbottom, sub_zero]
  let T (n : ℕ) := ⌊t 3 * n⌋₊
  let V (n : ℕ) := max ⌊t 1 * n⌋₊ (2 * T n)
  have hsample : t 3 ≤ 921 / 7700 := by norm_num [t, anchor]; linarith only [hal]
  have hTbound (n : ℕ) : (T n : ℝ) ≤ (921 / 7700) * n :=
    (Nat.floor_le (mul_nonneg (hlo 3 (by decide)) (Nat.cast_nonneg n))).trans
      (mul_le_mul_of_nonneg_right hsample (Nat.cast_nonneg n))
  have hbud (n : ℕ) : 7 * T n ≤ n := by
    have hm := mul_le_mul_of_nonneg_left (hTbound n) (by norm_num : (0 : ℝ) ≤ 7)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hd : (7 : ℝ) * T n ≤ n := by linarith only [hm, hn]
    exact_mod_cast hd
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 (t 3)) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (hlo 3 (by decide))))
  have hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 (t 1)) := by
    have hfloor : Tendsto (fun n : ℕ => (⌊t 1 * n⌋₊ : ℝ) / n) U (𝓝 (t 1)) :=
      tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (hlo 1 (by decide))))
    have hle : 2 * t 3 ≤ t 1 := by norm_num [t, anchor]; linarith only [hal]
    have hmax := hfloor.max (hT.const_mul 2)
    rw [max_eq_left hle] at hmax
    apply hmax.congr fun n => ?_
    simp only [V, Nat.cast_max, Nat.cast_mul, Nat.cast_ofNat]
    rw [← mul_div_assoc, max_div_div_right (Nat.cast_nonneg n)]
  let R (n : ℕ) := rowResidues (S n) (x n) (T n)
  let W (n : ℕ) := rowResidues (S n) (x n) (V n)
  have hsub (n : ℕ) : (R n + R n).card ≤ (W n).card :=
    Finset.card_le_card (double_projection_subset (le_max_right _ _))
  have hR := projectedPrefixLimit U S P x a hP.toIsProfile hx T (t 3) hT
  rw [show windowMass P a (t 3) = P (t 3) from hmatch] at hR
  have hW := projectedPrefixLimit U S P x a hP.toIsProfile hx V (t 1) hV
  let good (n e : ℕ) := GrowthQuotient (S n) n (x n) e (T n)
  have hexists : ∀ᶠ n in U, ∃ e, good n e := by
    filter_upwards [hP.omits, hclass, hx.mem] with n hn hc hs
    exact exists_growthQuotient hn hc.1 hs hc.2 (hbud n)
  classical
  let eₙ (n : ℕ) : ℕ := if h : ∃ e, good n e then h.choose else 0
  have hgood : ∀ᶠ n in U, good n (eₙ n) := by
    filter_upwards [hexists] with n hn
    rw [show eₙ n = hn.choose from dite_eq_left hn]
    exact hn.choose_spec
  by_cases hsmall : ∀ᶠ n in U, eₙ n < 300
  swap
  · have hlarge : ∀ᶠ n in U, 300 ≤ eₙ n :=
      (Ultrafilter.eventually_not.mpr hsmall).mono fun _ hn => le_of_not_gt hn
    have hlim := le_of_tendsto_of_tendsto (hR.const_mul 2)
      (hW.add (hx.tendsto.div_const 300)) ?_
    swap
    · filter_upwards [hgood, hlarge] with n hn hlarge'
      have hco : (300 : ℝ) ≤ eₙ n := by exact_mod_cast hlarge'
      have he : (0 : ℝ) < eₙ n := (by norm_num : (0 : ℝ) < 300).trans_le hco
      have h := hn.2.2.2.2.2.2
      change 2 * (R n).card * eₙ n ≤ (R n + R n).card * eₙ n + x n at h
      have hr : (2 * (R n).card : ℝ) * eₙ n ≤ ((W n).card : ℝ) * eₙ n + x n := by
        exact_mod_cast h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hsub n)) _)
      have hd : (2 * (R n).card : ℝ) ≤ (W n).card + (x n : ℝ) / eₙ n := by
        apply (mul_le_mul_iff_right₀ he).mp
        rw [mul_add, mul_comm (eₙ n : ℝ) ((x n : ℝ) / eₙ n), div_mul_cancel₀ _ he.ne']
        nlinarith only [hr]
      have hb := hd.trans (add_le_add_right
        (div_le_div_of_nonneg_left (Nat.cast_nonneg (x n)) (by norm_num : (0 : ℝ) < 300) hco) _)
      have hb' := div_le_div_of_nonneg_right hb (Nat.cast_nonneg n)
      have hswap : ((x n : ℝ) / 300) / n = ((x n : ℝ) / n) / 300 := by
        rw [← div_mul_eq_div_div, ← div_mul_eq_div_div, mul_comm]
      rw [add_div, hswap, mul_div_assoc] at hb'
      exact hb'
    change 2 * P (t 3) ≤ z 1 + a / 300 at hlim
    have hend : ((7 / 8 + 1 / 600 : ℝ) * (1223 / 20020)) < benchmark := by norm_num [benchmark]
    linarith only [hex, hplain, hlim, hdiag, hend, har]
  obtain ⟨e, _, hconst⟩ := boundedEventuallyConst U eₙ 300 (hsmall.mono fun _ hn => hn.le)
  have hfix : ∀ᶠ n in U, good n e := by
    filter_upwards [hgood, hconst] with n hn hc
    simpa only [hc] using hn
  have he : 0 < e := hfix.exists.choose_spec.1
  have : NeZero e := ⟨he.ne'⟩
  obtain ⟨Q, hQ⟩ := exists_eventually_eq_of_finite U
    (fun n => (R n).image (ZMod.cast : ZMod (x n) → ZMod e))
  have hQ₀ : (0 : ZMod e) ∈ Q := by
    obtain ⟨n, hn⟩ := hQ.exists
    rw [← hn]
    exact Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
  have hrank : 8 * Q.card ≤ e + 4 := by
    have hQc : 0 < Q.card := Finset.card_pos.mpr ⟨0, hQ₀⟩
    have hlim := le_of_tendsto_of_tendsto (hx.tendsto.const_mul (2 * (Q.card : ℝ) - 1))
      (hW.const_mul (e : ℝ)) ?_
    swap
    · filter_upwards [hfix, hQ] with n hn hqn
      have h := hn.2.2.2.2.2.1
      change (((R n).image (ZMod.cast : ZMod (x n) → ZMod e)).card * 2 - 1) * x n ≤
        (R n + R n).card * e at h
      rw [hqn] at h
      have hc : (((Q.card * 2 - 1 : ℕ) : ℝ) * x n) ≤ (e : ℝ) * (W n).card := by
        have h' := h.trans (Nat.mul_le_mul_right _ (hsub n))
        rw [mul_comm (W n).card] at h'
        exact_mod_cast h'
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_comm (Q.card : ℝ)] at hc
      simpa only [← mul_div_assoc] using div_le_div_of_nonneg_right hc (Nat.cast_nonneg n)
    change (2 * (Q.card : ℝ) - 1) * a ≤ (e : ℝ) * z 1 at hlim
    have hmul := mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg (α := ℝ) e)
    have hr : (8 * (Q.card : ℝ)) ≤ (e : ℝ) + 4 :=
      (mul_le_mul_iff_right₀ ha).mp (by nlinarith only [hlim, hmul])
    exact_mod_cast hr
  rcases highFourth_rank he hfix.exists.choose_spec.2.2.1 hrank with ⟨rfl, hr⟩ | hr
  · obtain ⟨b, hb⟩ := exists_eventually_eq_of_finite U (fun n => (n : ZMod 13))
    have hfix' : ∀ᶠ n : ℕ in U, (n : ZMod 13) = b ∧ good n 13 ∧
        (R n).image (ZMod.cast : ZMod (x n) → ZMod 13) = Q := hb.and (hfix.and hQ)
    have hmiss : b ∉ OpenMathAgents.sumFinset (fun _ : Fin 7 => Q) := by
      obtain ⟨n, hbn, hn, hqn⟩ := hfix'.exists
      have h := hn.2.2.2.2.1
      change (n : ZMod 13) ∉ OpenMathAgents.sumFinset (fun _ : Fin 7 =>
        (R n).image (ZMod.cast : ZMod (x n) → ZMod 13)) at h
      rwa [hbn, hqn] at h
    have hf := high_fourth_thirteen_profile_le hP hal hx hr hQ₀ hmiss hfix' hTbound
    norm_num [benchmark] at hex
    linarith only [hf, hex]
  · have hcount := growth_prefix_limit hP hx (fun _ => rfl) ht hT
      ((hfix.and hQ).mono fun _ hn => ⟨hn.1.2.1, hn.2⟩)
    have hj : (36 : ℝ) * Q.card ≤ (5 : ℝ) * e := by exact_mod_cast hr
    have hcost := mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr ht.le)
    have hwide : P (t 3) ≤ (5 / 36) * (t 3 - a) := by
      apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr he : (0 : ℝ) < e)).mp
      nlinarith only [hcount, hcost]
    norm_num [t, anchor, benchmark] at hwide hplain hex
    linarith only [hwide, hplain, hex, har]

end Erdos361.A15
