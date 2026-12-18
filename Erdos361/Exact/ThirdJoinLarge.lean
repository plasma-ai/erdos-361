module

public import Erdos361.Exact.ThirdExtendProfileLarge
import Erdos361.UpperBound.Anchors.A10.PairTail
import Erdos361.UpperBound.Anchors.A10.P8Packing
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Large minimum scales at nineteen sixtieths

An excess on two windows forces the positive labels into at most
one third of the quotient. Their total mass then falls short of
the order-seven bound. At minimum scale at least one seventh the equal pair
therefore forces a full interval ending at the cutoff.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Two further positive labels cost strictly less than twice the cutoff,
even when the nominal budget is attained. -/
theorem third_join_pair {s u v : ℝ} (hP : StandingProfile U S P a)
    (h60 : ∀ᶠ n in U, 60 ∣ n) (hl : 256 / 825 ≤ s) (hr : s ≤ 19 / 60)
    (hm : P s = (2 * s - 1 / 6) / 7) (ha : 2 / 15 ≤ a)
    (hu : 0 ≤ u) (huv : u ≤ v) (hb : 2 * (u + v) ≤ 1 + a) :
    windowMass P a u + windowMass P a v ≤ a / 2 := by
  classical
  by_contra! hex
  have hs : 0 ≤ s := by linarith
  have has : a ≤ s := by
    by_contra! h
    have hz := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ h.le
    linarith
  have hH : 0 ≤ 1 / 2 - a := by linarith
  obtain ⟨e, b, C, he, hodd, _, _, hC₀, hC, _, htarget, htail⟩ :=
    A10.exists_fourfoldPairTail hP h60 (by linarith) hu huv hb hex
  have htail' (c : ZMod e) (hc : c ∈ C) : LabelTail U S e c (1 / 2 - a) := by
    intro ε hε
    filter_upwards [htail c hc ε hε] with n hn
    intro z hz hle
    exact hn z hz ((mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hle)
  let _ : NeZero e := ⟨by omega⟩
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U hs e
  let A := insert 0 (Finset.univ.filter (fun r : ZMod e => 0 < μ r))
  have hA₀ : 0 ∈ A := Finset.mem_insert_self _ _
  have hcost (r : ZMod e) (hr : r ∈ A) :
      ∃ z, 0 ≤ z ∧ z < s ∧ LabelCost U S e r z := by
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ⟨0, le_rfl, by linarith, labelCost_zero e⟩
    have hμ := (Finset.mem_filter.mp hr).2
    obtain ⟨hpack, hleast⟩ := labelPacking (NeZero.pos e) hP hs hL hμ
    exact ⟨lam r, by linarith, by linarith, labelCost_of_leastScale hP.le_atTop hL hμ⟩
  have hmiss : b ∉ C + A + A := by
    intro h
    obtain ⟨_, hw, r, hr, rfl⟩ := Finset.mem_add.mp h
    obtain ⟨c, hc, q, hq, rfl⟩ := Finset.mem_add.mp hw
    obtain ⟨z, hz₀, hz, hzc⟩ := hcost q hq
    obtain ⟨w, _, hw, hwc⟩ := hcost r hr
    have hh := labelTail_add_labelCost (add_nonneg hH hz₀)
      (labelTail_add_labelCost hH (htail' c hc) hzc) hwc
    linarith [one_le_of_labelTail_target hP htarget hh]
  obtain ⟨n, hn, hbn⟩ := (h60.and htarget).exists
  have hsupport := A10.halfSupport_twoSlotPacking hodd hn hC₀ hA₀ hC (hbn.symm ▸ hmiss)
  have hcard : 3 * (A.card : ℝ) ≤ e := by exact_mod_cast (show 3 * A.card ≤ e by omega)
  have hmass : (∑ r ∈ A, μ r) = (e : ℝ) * P s := by
    rw [← sum_labelMass hP.toIsProfile hL]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro r _ hr
    apply le_antisymm _ (labelMass_nonneg hL r)
    exact le_of_not_gt (fun h => hr
      (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨by simp, h⟩)))
  have hsum := Finset.sum_le_sum (s := A) (fun r _ =>
    (labelMass_le_width (NeZero.pos e) hP hs hL r).trans (max_le (sub_nonneg.mpr has) le_rfl))
  rw [hmass, Finset.sum_const, nsmul_eq_mul] at hsum
  have hle : 3 * P s ≤ s - a := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos e) : (0 : ℝ) < e)
    linarith [mul_le_mul_of_nonneg_right hcard (sub_nonneg.mpr has)]
  linarith

theorem third_join_self_pair {s : ℝ} (hP : StandingProfile U S P a)
    (h60 : ∀ᶠ n in U, 60 ∣ n) (hl : 256 / 825 ≤ s) (hr : s ≤ 19 / 60)
    (hm : P s = (2 * s - 1 / 6) / 7) (ha : 2 / 15 ≤ a) :
    windowMass P a ((1 + a) / 4) ≤ a / 4 := by
  linarith [third_join_pair hP h60 hl hr hm ha (show 0 ≤ (1 + a) / 4 by linarith)
    le_rfl (by linarith)]

/-- The only remaining large scale is one quarter. -/
theorem third_join_large (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hm : P (19 / 60) = 1 / 15) (ha : 1 / 7 ≤ a) : P (1 / 4) = 0 := by
  apply Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  by_contra! hb
  have h := third_join_self_pair (s := 19 / 60) hP (hS.mono fun _ hn => hn.1)
    (by norm_num) le_rfl (by linarith) (by linarith)
  rw [windowMass, Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
    ((1 + a) / 4 - a) (by linarith), sub_zero] at h
  have hts : (1 + a) / 4 < 19 / 60 := by linarith
  exact third_extend_large_tail hP hS le_rfl (by norm_num) (by linarith) hts
    (by linarith [Shared.profile_sub_le hP.toIsProfile hts.le]) (by linarith) (by linarith) hb

end Erdos361.Reciprocal
