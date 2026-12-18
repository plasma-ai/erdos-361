module

public import Erdos361.UpperBound.Rows.Row21.Low

import Erdos361.UpperBound.Anchors.A15.TripledTails
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.Row21.TripledSaturated
import Erdos361.UpperBound.Rows.Row26.TripledEight
import Erdos361.UpperBound.Rows.T2.ProjectedPower
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The top window of row 21 -/

@[expose] public section

open Filter Topology
open scoped BigOperators Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row21

open Shared A15

private theorem top_order {S : AddSubmonoid ℕ} {n x T e : ℕ} {C : Finset (ZMod e)}
    (Q : T2.PowerQuotient S n x T 3 e C) (hx : 0 < x)
    (hex : (x : ℝ) / 3 < (rowResidues S x T).card) :
    3 * C.card = e + 1 := by
  have h := mul_lt_mul_of_pos_right hex (Nat.cast_pos.mpr Q.order_pos : (0 : ℝ) < e)
  have hcap : ((rowResidues S x T).card : ℝ) * e ≤ C.card * x := by exact_mod_cast Q.capacity
  have hlt : (e : ℝ) < 3 * C.card := by
    apply lt_of_mul_lt_mul_right _ (Nat.cast_pos.mpr hx : (0 : ℝ) < x).le
    nlinarith only [h, hcap]
  have hnat : e < 3 * C.card := by exact_mod_cast hlt
  have := Q.rank
  omega

private theorem doubled_top_tail {S : AddSubmonoid ℕ} {n x T e : ℕ} {C : Finset (ZMod e)}
    (Q : T2.PowerQuotient S n x T 3 e C) (hxS : x ∈ S) (hx : 0 < x)
    (hex : (x : ℝ) / 3 < (rowResidues S x T).card) :
    ∀ z : ℕ, 2 * (T + e) ≤ z → (z : ZMod e) ∈ C + C → z ∈ S := by
  have he : (0 : ℝ) < e := Nat.cast_pos.mpr Q.order_pos
  have hrank : (3 : ℝ) * C.card = e + 1 := by exact_mod_cast top_order Q hx hex
  let H : ℝ := ∑ c ∈ C, (windowHoles S x e T c : ℝ)
  have hH : H = (C.card : ℝ) * (x / e : ℕ) - (rowResidues S x T).card := by
    have h := sum_windowHoles (T := T) hxS hx Q.order_pos Q.order_dvd
    rwa [Q.projection] at h
  have hdiv : (e : ℝ) * (x / e : ℕ) = x := by
    exact_mod_cast (show e * (x / e) = x by rw [Nat.mul_comm, Nat.div_mul_cancel Q.order_dvd])
  have hH' : (e : ℝ) * H = (C.card : ℝ) * x - e * (rowResidues S x T).card := by
    rw [hH, mul_sub, mul_left_comm (e : ℝ), hdiv]
  have hthree : 3 * H < (x / e : ℕ) := by
    apply lt_of_mul_lt_mul_left _ he.le
    nlinarith only [hdiv, hH', mul_lt_mul_of_pos_left hex he,
      congrArg (fun y : ℝ => y * x) hrank]
  have hholes (p : ZMod e) (hp : p ∈ C) (q : ZMod e) (hq : q ∈ C) :
      windowHoles S x e T p + windowHoles S x e T q < x / e := by
    have hp' : (windowHoles S x e T p : ℝ) ≤ H :=
      Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) hp
    have hq' : (windowHoles S x e T q : ℝ) ≤ H :=
      Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) hq
    have hH₀ : 0 ≤ H := (Nat.cast_nonneg _).trans hp'
    exact_mod_cast (show (windowHoles S x e T p : ℝ) + windowHoles S x e T q < (x / e : ℕ) by
      linarith only [hp', hq', hthree, hH₀])
  intro z hz hr
  have hr' : (z : ZMod e) ∈ sumFinset (fun _ : Fin 1 => C + C) := by
    simpa only [T2.constant_sumFinset, one_nsmul] using hr
  exact repeated_core_tail hxS Q.order_pos Q.order_dvd (by decide : 0 < 1) hholes hr' z rfl (by omega)

private theorem top_eight_label : ∀ m : ZMod 8, 420 * m = 0 ∨ 420 * m = 4 := by
  decide +kernel

private theorem top_eight_shape {C : Finset (ZMod 8)} (hzero : 0 ∈ C) (hcard : C.card = 3)
    (homit : (4 : ZMod 8) ∉ (3 : ℕ) • C) :
    ∃ r q : ZMod 8, C = {0, r, q} ∧ (4 : ZMod 8) * r = 4 ∧ (4 : ZMod 8) * q = 4 ∧
      r ≠ q ∧ r + q ≠ 4 := by
  have h : ∀ C : Finset (ZMod 8), 0 ∈ C → C.card = 3 → (4 : ZMod 8) ∉ (3 : ℕ) • C →
      ∃ r q : ZMod 8, C = {0, r, q} ∧ (4 : ZMod 8) * r = 4 ∧ (4 : ZMod 8) * q = 4 ∧
        r ≠ q ∧ r + q ≠ 4 := by decide +kernel
  exact h C hzero hcard homit

/-- The short top window has mass at most a third of its scale under strict excess at the cutoff. -/
theorem topGate {s lo hi : ℝ} (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 43 / 140)
    (hlo : 0 < lo) (hhi : hi ≤ 39 / 1000) : TopGateOn s lo hi := by
  classical
  intro U S P a hP hclass ha₀ ha₁ hex hbudget
  by_contra! hviol
  let x := fun n => leastPositive (S n)
  have ha := hlo.trans_le ha₀
  have hx := Row2.minimumPeriod hP (hclass.mono fun _ h => h.2) ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨W, -, hW, hbud, hsame, hmass⟩ := inwardTrim U S P x a (fun n => n) 1 3 (fun _ => s)
    hP.toIsProfile hx hone (by linarith) (fun _ => by linarith)
    (by simpa [nsmul_eq_mul] using hbudget.le)
  let T := W 0
  have hTbud : ∀ᶠ n in U, 3 * T n + 1 ≤ n + x n := by
    filter_upwards [hbud] with n hn
    have heq (j : Fin 3) : W j n = T n := le_antisymm (hsame j 0 le_rfl n) (hsame 0 j le_rfl n)
    simpa only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id] using hn
  let δ := (windowMass P a s - a / 3) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨B, hB⟩ := exists_nat_gt (1 / (3 * δ))
  have hgap := ((hmass 0).sub (hx.tendsto.const_mul (1 / 3))).eventually
    (lt_mem_nhds (show δ < windowMass P a s - (1 / 3) * a by dsimp [δ]; linarith))
  have hxU : ∀ᶠ n in U, (x n : ℝ) / n < 1 :=
    hx.tendsto.eventually (gt_mem_nhds (by linarith))
  have hraw : ∀ᶠ n in U, ∃ (e : Fin B) (C : Finset (ZMod e.val)),
      T2.PowerQuotient (S n) n (x n) (T n) 3 e.val C ∧
      (x n : ℝ) / 3 < (rowResidues (S n) (x n) (T n)).card := by
    filter_upwards [hTbud, hgap, hclass, hP.omits, hxU, hP.le_atTop (eventually_gt_atTop 0)] with
      n hbudget hgap hclass hn hxU hn₀
    obtain ⟨e, C, Q⟩ := T2.exists_powerQuotient (Row2.leastPositive_mem hclass.2) hclass.2 hn
      (by decide : 0 < 3) hbudget
    let R := (rowResidues (S n) (x n) (T n)).card
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have heR : (0 : ℝ) < e := Nat.cast_pos.mpr Q.order_pos
    have hquot : δ < ((R : ℝ) - (1 / 3) * x n) / n := by
      rwa [sub_div, mul_div_assoc]
    have hgap' : δ * n < R - (x n : ℝ) / 3 := by
      linarith only [(lt_div_iff₀ hnR).mp hquot]
    have hex' : (x n : ℝ) / 3 < R := by linarith [mul_pos hδ hnR]
    have hrank : (3 : ℝ) * C.card = e + 1 := by exact_mod_cast top_order Q hclass.2 hex'
    have hcap : (R : ℝ) * e ≤ C.card * x n := by exact_mod_cast Q.capacity
    have hxN : (x n : ℝ) < n := (div_lt_one hnR).mp hxU
    have hbound : (e : ℝ) < 1 / (3 * δ) := by
      apply (lt_div_iff₀ (by positivity : 0 < 3 * δ)).mpr
      apply lt_of_mul_lt_mul_right _ hnR.le
      nlinarith only [mul_lt_mul_of_pos_right hgap' heR, hcap, hxN,
        congrArg (fun v : ℝ => v * x n) hrank]
    exact ⟨⟨e, by exact_mod_cast hbound.trans hB⟩, C, Q, hex'⟩
  obtain ⟨⟨e, _⟩, he⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hraw
  have he₀ : 0 < e := by
    obtain ⟨_, _, Q, _⟩ := he.exists
    exact Q.order_pos
  let _ : NeZero e := ⟨he₀.ne'⟩
  obtain ⟨C, hC⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp he
  obtain ⟨b, hb⟩ := exists_eventually_eq_of_finite U (fun n : ℕ => (n : ZMod e))
  obtain ⟨n, ⟨Q, hEx⟩, hclass', hbn⟩ := (hC.and (hclass.and hb)).exists
  have hrank : 3 * C.card = e + 1 := top_order Q hclass'.2 hEx
  have h420 : ¬ e ∣ 420 := fun h => Q.omits_order (h.trans hclass'.1)
  have hrank₂ := Q.partial_rank 2 (by decide) (by decide)
  rw [two_nsmul] at hrank₂
  let V (n : ℕ) := T n + e
  have hV : Tendsto (fun n : ℕ => (V n : ℝ) / n) U (𝓝 s) := by
    simpa only [V, Nat.cast_add, add_div, add_zero] using
      (hW 0).add ((tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hP.le_atTop)
  have htails : ∀ᶠ n in U, ∀ z : ℕ, 2 * V n ≤ z → (z : ZMod e) ∈ C + C → z ∈ S n := by
    filter_upwards [hC, hclass] with n hQ hn
    exact doubled_top_tail hQ.1 (Row2.leastPositive_mem hn.2) hn.2 hQ.2
  by_cases hEight : e = 8
  · subst e
    have hb4 : b = (4 : ZMod 8) := by
      obtain ⟨m, hm⟩ := hclass'.1
      have hb' : b = 0 ∨ b = (4 : ZMod 8) := by
        rw [← hbn, hm, Nat.cast_mul]
        exact top_eight_label m
      rcases hb' with hb' | hb'
      · exact (Q.omits_order ((ZMod.natCast_eq_zero_iff _ _).mp (hbn.trans hb'))).elim
      · exact hb'
    have hb' : (4 : ZMod 8) ∉ (3 : ℕ) • C := by
      rw [← hb4, ← hbn]
      exact Q.omits
    obtain ⟨r, q, rfl, hr, hq, hne, hcomp⟩ := top_eight_shape Q.zero (by omega) hb'
    have hfloor : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) U (𝓝 s) :=
      tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by linarith)))
    have hlarge : ∀ᶠ n : ℕ in U, ⌊s * n⌋₊ + 2 * V n ≤ n := by
      have h := (hfloor.add (hV.const_mul 2)).eventually
        (gt_mem_nhds (show s + 2 * s < 1 by linarith))
      filter_upwards [h, hP.le_atTop (eventually_gt_atTop 0)] with n hn hn₀
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
      have hn' : ((⌊s * n⌋₊ + 2 * V n : ℕ) : ℝ) / n < 1 := by
        push_cast
        rwa [add_div, mul_div_assoc]
      exact_mod_cast ((div_lt_one hnR).mp hn').le
    have h := Row26.profile_le_of_doubleTails hP (by linarith) le_rfl hr hq hne hcomp
      (hb4 ▸ hb) hV hlarge htails
    unfold bound at hex
    linarith only [h, hex, hs₁]
  · have he₁ : 11 ≤ e := by
      by_contra! h
      have hcases : e = 2 ∨ e = 5 ∨ e = 8 := by omega
      rcases hcases with hcases | hcases | hcases
      · exact h420 (hcases.symm ▸ (by decide : 2 ∣ 420))
      · exact h420 (hcases.symm ▸ (by decide : 5 ∣ 420))
      · exact hEight hcases
    have htail (r : ZMod e) (hr : r ∈ C + C) :
        ProfileTail U S (1 : ZMod e) r (2 * s) := by
      intro ε hε
      have hlim := (hV.const_mul 2).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
      filter_upwards [htails, hlim, hP.le_atTop (eventually_gt_atTop 0)] with n hn hlim hn₀ z hz hzn
      rw [one_mul] at hz
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
      have hVn : (2 : ℝ) * V n < (2 * s + ε) * n :=
        (div_lt_iff₀ hnR).mp (by simpa only [mul_div_assoc] using hlim)
      exact hn z (by exact_mod_cast hVn.le.trans hzn) (by rw [hz]; exact hr)
    exact hex.not_ge (profile_le_of_tails hP hclass ha.le (by linarith) hs₀ (by linarith)
      (by linarith) hb htail (by omega))

end Erdos361.Row21
