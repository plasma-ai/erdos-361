module

public import Erdos361.UpperBound.Rows.Row21.Basic

import Erdos361.UpperBound.Anchors.A1.SixTails
import Erdos361.UpperBound.Anchors.A15.TripledTails
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Rows.T6.LabelWidth
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The order-eleven ninth-power cap

The ninth-power omission on a two-label support forces a tenfold pure hit in the nonzero
label. Its symmetric width leaves a dense zero fiber, whose double fills the zero tail.
Ten copies of a nonzero-label member must then stay above the floor from that tail. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.G27

open Shared A1 A15

private theorem ten_hit : ∀ b r : ZMod 11, r ≠ 0 →
    b ∉ 9 • ({0, r} : Finset (ZMod 11)) → 10 * r = b := by decide +kernel

theorem terminal420_ninefold_eleven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} {T : ℕ → ℕ} {b : ZMod 11} {B : Finset (ZMod 11)}
    (hP : StandingProfile U S P a) (ha₀ : 63 / 1000 ≤ a) (ha₁ : a ≤ 327 / 5000)
    (hat : a < t) (ht : 9 * t ≤ 1 + a) (hw : t - a ≤ 62 / 1125)
    (hviol : (59 / 500 : ℝ) * a < windowMass P a t)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
      U (𝓝 (windowMass P a t)))
    (hfix : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b ∧ 0 < leastPositive (S n) ∧
      leastPositive (S n) ∈ S n ∧ 11 ∣ leastPositive (S n) ∧
      (rowResidues (S n) (leastPositive (S n)) (T n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 11) = B)
    (hB₀ : 0 ∈ B) (hj : B.card = 2) (hmiss : b ∉ 9 • B) : False := by
  classical
  obtain ⟨u, v, huv, hB⟩ := Finset.card_eq_two.mp hj
  have hu : (0 : ZMod 11) = u ∨ 0 = v := by
    simpa only [hB, Finset.mem_insert, Finset.mem_singleton] using hB₀
  obtain ⟨r, hr, heq⟩ : ∃ r : ZMod 11, r ≠ 0 ∧ B = {0, r} := by
    rcases hu with rfl | rfl
    · exact ⟨v, huv.symm, hB⟩
    · exact ⟨u, huv, hB.trans (by ext z; simp [or_comm])⟩
  have hhit := ten_hit b r hr (by simpa only [heq] using hmiss)
  let x n := leastPositive (S n)
  let F (n : ℕ) (q : ZMod 11) := windowFiber (S n) (x n) 11 (T n) q
  have hl := hP.le_atTop
  have hscale : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a) := hP.scale
  have hconst (q : ℝ) : Tendsto (fun n : ℕ => q * n / n) U (𝓝 q) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  have hxT : ∀ᶠ n in U, x n < T n :=
    (eventually_lt_of_tendsto hl hscale hT hat).mono fun n hn => by exact_mod_cast hn
  have hhT : ∀ᶠ n in U, 0 < n ∧ (T n : ℝ) < (119 / 1000 : ℝ) * n := by
    have h := eventually_lt_of_tendsto hl hT (hconst (119 / 1000)) (by linarith)
    filter_upwards [hl (eventually_gt_atTop 0), h] with n hn hTn
    exact ⟨hn, hTn⟩
  have hxlo : ∀ᶠ n in U, (629 / 10000 : ℝ) * n < x n :=
    eventually_lt_of_tendsto hl (hconst (629 / 10000)) hscale (by linarith)
  have hm {n : ℕ} {q : ZMod 11} {z : ℕ} (hz : z ∈ F n q) :
      z ≤ T n ∧ T n < z + x n ∧ (z : ZMod 11) = q ∧ z ∈ S n := by
    have h : z ∈ lastWindow (x n) (T n) ∧ (z : ZMod 11) = q ∧ z ∈ S n := by
      simpa only [F, windowFiber, Finset.mem_filter] using hz
    have hW := mem_lastWindow.mp h.1
    exact ⟨hW.1, hW.2, h.2.1, h.2.2⟩
  have hμexists (q : ZMod 11) : ∃ μ : ℝ, Tendsto (fun n => ((F n q).card : ℝ) / n) U (𝓝 μ) := by
    have hbound : ∀ᶠ n in U, 0 ≤ ((F n q).card : ℝ) / n ∧ ((F n q).card : ℝ) / n ≤ 2 := by
      filter_upwards [hhT] with n hn
      have hcard : (F n q).card ≤ T n + 1 :=
        (Finset.card_le_card (show F n q ⊆ Finset.range (T n + 1) from fun z hz =>
          Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hm hz).1))).trans_eq (Finset.card_range _)
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn.1
      have hcR : ((F n q).card : ℝ) ≤ T n + 1 := by exact_mod_cast hcard
      exact ⟨by positivity, (div_le_iff₀ hn').mpr (by linarith [hn.2])⟩
    obtain ⟨μ, -, -, hμ⟩ := boundedTendsto U _ 0 2 hbound
    exact ⟨μ, hμ⟩
  obtain ⟨μ, hμ⟩ := hμexists r
  obtain ⟨μ₀, hμ₀⟩ := hμexists 0
  have hsum : μ₀ + μ = windowMass P a t := by
    apply tendsto_nhds_unique (hμ₀.add hμ)
    refine hz.congr' ?_
    filter_upwards [hfix] with n hn
    obtain ⟨-, hx₀, hxS, hdiv, hBn⟩ := hn
    have h := sum_card_windowFiber (T := T n) hxS hx₀ hdiv
    rw [hBn, heq, Finset.sum_insert (by simpa using hr.symm), Finset.sum_singleton] at h
    change ((rowResidues (S n) (x n) (T n)).card : ℝ) / n =
      ((F n 0).card : ℝ) / n + ((F n r).card : ℝ) / n
    rw [← h, Nat.cast_add, add_div]
  have hres : ∀ᶠ n : ℕ in U, (10 : ZMod 11) * r = (n : ZMod 11) :=
    hfix.mono fun _ hn => hhit.trans hn.1.symm
  have hwidth {ρ : ℝ} (hρ : 0 ≤ ρ)
      (hf : ∀ᶠ n in U, ∀ z ∈ F n r, (1 / 10 - ρ) * n ≤ z)
      (hρ' : (119 / 1000 : ℝ) ≤ 1 / 10 + ρ) : μ ≤ ρ / 11 := by
    apply T6.labelWidth_le_radius (by decide : 0 < 11) (by decide : 2 ≤ 10) r hρ hl
      hP.omits hres (θ := fun _ => 0) ?_ (by simp) hμ
    filter_upwards [hf, hhT] with n hfn hn z hz
    obtain ⟨hzT, -, hzr, hzS⟩ := hm hz
    have hu := (show (z : ℝ) ≤ T n by exact_mod_cast hzT).trans hn.2.le
    simp only [sub_zero, add_zero]
    exact ⟨hzS, hzr, hfn z hz, hu.trans (mul_le_mul_of_nonneg_right hρ' (Nat.cast_nonneg n))⟩
  have hfirst : μ ≤ (371 / 10000 : ℝ) / 11 := by
    apply hwidth (by norm_num) ?_ (by norm_num)
    filter_upwards [hxT, hxlo] with n hn hxn z hz
    have hz₀ : 0 < z := by have := (hm hz).2.1; omega
    have hzmin : x n ≤ z := Nat.sInf_le ⟨hz₀, (hm hz).2.2.2⟩
    have hrz : (x n : ℝ) ≤ z := by exact_mod_cast hzmin
    norm_num
    linarith
  have hzero : a < 22 * μ₀ := by linarith
  have hdense : ∀ᶠ n in U, x n < 22 * (F n 0).card := by
    have hlim : Tendsto (fun n => (22 : ℝ) * (F n 0).card / n) U (𝓝 (22 * μ₀)) := by
      simpa only [mul_div_assoc] using hμ₀.const_mul (22 : ℝ)
    have h := eventually_lt_of_tendsto hl hscale hlim hzero
    exact h.mono fun _ hn => by exact_mod_cast hn
  have htail : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod 11) = 0 → (6 / 25 : ℝ) * n ≤ y → y ∈ S n := by
    filter_upwards [hfix, hhT, hdense] with n hn ht' hd y hyr hy
    obtain ⟨-, -, hxS, hdiv, -⟩ := hn
    have hcnt : (F n 0).card ≤ x n / 11 :=
      card_windowFiber_le_div (S := S n) (by decide : 0 < 11) hdiv (T n) 0
    have hdiv' : 11 * (x n / 11) = x n := Nat.mul_div_cancel' hdiv
    have hholes : windowHoles (S n) (x n) 11 (T n) 0 +
        windowHoles (S n) (x n) 11 (T n) 0 < x n / 11 := by
      unfold windowHoles
      change x n / 11 - (F n 0).card + (x n / 11 - (F n 0).card) < x n / 11
      omega
    have hheight : T n + T n ≤ y := by
      have : (T n : ℝ) + T n ≤ y := by
        linarith only [ht'.2, hy, Nat.cast_nonneg (α := ℝ) n]
      exact_mod_cast this
    exact A15.pair_tail_of_holes hxS (by decide) hdiv hholes (by simpa using hyr) hheight
  have hfloor : ∀ᶠ n in U, ∀ z ∈ F n r, (19 / 250 : ℝ) * n ≤ z := by
    filter_upwards [hfix, htail, hP.omits] with n hb htn homit z hz
    obtain ⟨-, -, hzr, hzS⟩ := hm hz
    by_contra! hh
    have hle : 10 * z ≤ n := by
      have : (10 : ℝ) * z ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact_mod_cast this
    have hmem : n - 10 * z ∈ S n := by
      apply htn
      · rw [Nat.cast_sub hle, Nat.cast_mul, hzr]
        change (n : ZMod 11) - (10 : ZMod 11) * r = 0
        rw [hhit, hb.1, sub_self]
      · rw [Nat.cast_sub hle, Nat.cast_mul]
        norm_num only [Nat.cast_ofNat]
        linarith only [hh]
    have hmul : 10 * z ∈ S n := by simpa [smul_eq_mul] using (S n).nsmul_mem hzS 10
    exact homit (by simpa [Nat.sub_add_cancel hle] using (S n).add_mem hmem hmul)
  have hlast : μ ≤ (3 / 125 : ℝ) / 11 := by
    apply hwidth (by norm_num) ?_ (by norm_num)
    simpa only [show (1 / 10 - 3 / 125 : ℝ) = 19 / 250 by norm_num] using hfloor
  have hdiff : Tendsto (fun n => ((T n - x n : ℕ) : ℝ) / n) U (𝓝 (t - a)) := by
    refine (hT.sub hscale).congr' ?_
    filter_upwards [hxT] with n hn
    rw [Nat.cast_sub hn.le, sub_div]
  have hsmall : μ₀ ≤ (t - a) / 11 := by
    have he : Tendsto (fun n : ℕ => (11 : ℝ) / n) U (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (11 : ℝ)).mono_left hl
    have hc : 11 * μ₀ ≤ t - a := by
      have hlim := hdiff.add he
      rw [add_zero] at hlim
      apply le_of_tendsto_of_tendsto (hμ₀.const_mul 11) hlim
      filter_upwards [hxT] with n hn
      have hcount := card_mul_le_of_same_label (by decide : 0 < 11) (F n 0) (lo := x n)
        (hi := T n) (0 : ZMod 11) (fun z hz => by
          have hd := hm hz
          have hz₀ : 0 < z := by omega
          exact ⟨Nat.sInf_le ⟨hz₀, hd.2.2.2⟩, hd.1, hd.2.2.1⟩)
      have hcast : (11 : ℝ) * (F n 0).card ≤ ((T n - x n : ℕ) : ℝ) + 11 := by exact_mod_cast hcount
      simpa only [mul_div_assoc, add_div] using div_le_div_of_nonneg_right hcast (Nat.cast_nonneg n)
    linarith
  linarith only [hsum, hviol, hsmall, hlast, hw, ha₀]

end Erdos361.G27
