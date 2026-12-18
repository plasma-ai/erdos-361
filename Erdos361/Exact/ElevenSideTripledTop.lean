module

public import Erdos361.Exact.ElevenSideData
public import Erdos361.UpperBound.Anchors.A15.TripledWidths
import all Erdos361.UpperBound.Rows.Row21.Top
import Erdos361.UpperBound.Anchors.A1.Labels
import Erdos361.UpperBound.Rows.Row21.Main
import Erdos361.UpperBound.Rows.Row21.TripledSaturated
import Erdos361.UpperBound.Rows.Row26.TripledEight
import Erdos361.UpperBound.Rows.T2.ProjectedPower
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The top window at equality on the rising order-eleven segment -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared A15 Row21

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- A support leaving at most four elevenths of the classes available
cannot recover the strict deficit at three tenths. -/
theorem eleven_side_tripled_tails (D : ElevenSideData U S P a s)
    {e : ℕ} [NeZero e] {b : ZMod e} {C : Finset (ZMod e)} {H : ℝ}
    (hHs : H + s < 1) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ r ∈ C, ProfileTail U S (1 : ZMod e) r H)
    (hcard : 11 * (e - C.card) ≤ 4 * e) : False := by
  have hε : 0 < (1 - H - s) / 2 := by linarith
  have hall := C.eventually_all.mpr fun r hr => htail r hr _ hε
  have htail' : ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod e) ∈ C →
      (1 - (s + (1 - H - s) / 2)) * n ≤ z → z ∈ S n := by
    filter_upwards [hall] with n hn z hz hzn
    refine hn _ hz z (one_mul _) (le_of_eq_of_le ?_ hzn)
    ring
  have hlayer := A1.layer_le_card D.hP hb htail' (by norm_num) D.hl.le
    (by linarith only [D.hu]) (by linarith)
  rw [A1.card_filter_sub_notMem] at hlayer
  have he : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_neZero e
  have hcard' : 11 * ((e - C.card : ℕ) : ℝ) ≤ 4 * e := by exact_mod_cast hcard
  have hrest : ((e - C.card : ℕ) : ℝ) * (s - 3 / 10) ≤ 4 * e / 11 * (s - 3 / 10) :=
    mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr D.hl.le)
  rw [D.hm] at hlayer
  unfold Row21.bound at hlayer
  linarith only [hlayer, hrest, mul_lt_mul_of_pos_right D.hlow he]

/-- The top window occupies at most one third of a period. -/
theorem eleven_side_top (D : ElevenSideData U S P a s) (ha₁ : a ≤ 39 / 1000) :
    windowMass P a s ≤ a / 3 := by
  classical
  have hP := D.hP
  have hclass := D.hS
  have hs₀ := D.hl
  have hs₁ := D.hu
  have ha := D.ha
  have hbudget : 3 * s < 1 + a := by linarith
  by_contra! hviol
  let x := fun n => leastPositive (S n)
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
    rw [D.hm] at h
    unfold Row21.bound at h
    linarith only [h, hs₁]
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
    exact eleven_side_tripled_tails D (by linarith only [hs₁]) hb htail (by omega)

/-- If the previous endpoint were on this same segment, the
window would have slope at least four elevenths. -/
theorem eleven_side_short (D : ElevenSideData U S P a s) (ha : a ≤ 39 / 1000) :
    s - a < 3 / 10 := by
  by_contra! h
  have hrow := Row21.holds (s - a) (by norm_num; linarith)
    (by norm_num; linarith only [D.hu, D.ha])
  have hb := Shared.profileLeOfThreshold U S P 420 (s - a) _ D.hP.toIsProfile (by linarith)
    (D.hD.and D.hP.omits) hrow
  norm_num at hb
  have htop := eleven_side_top D ha
  unfold windowMass at htop
  rw [D.hm] at htop
  unfold Row21.bound at htop
  linarith only [hb, htop, D.ha]

end Erdos361.Reciprocal
