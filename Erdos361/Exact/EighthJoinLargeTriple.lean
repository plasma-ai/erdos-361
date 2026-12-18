module

public import Erdos361.Exact.EighthJoinData
import Erdos361.Exact.EighthJoinLargeTripleCover
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row19.SplitWords
import Erdos361.UpperBound.Rows.T6.LabelWidth
import Erdos361.UpperBound.Rows.T7.TriplePrefix
import Erdos361.UpperBound.Rows.T7.TwoFibers
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The top triple at the switch to the order-five rise -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared

/-- A nonzero label whose quadruple hits the target has mass at
most the radius about one quarter. The other two labels are
bounded by the full width above the minimum. -/
private theorem eighth_join_triple_eight {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : EighthJoinData U S P a) (ha : 18 / 145 < a)
    (A : Finset (ZMod 8)) (h0 : 0 ∈ A) (hcard : A.card = 3)
    (hA : ∀ᶠ n : ℕ in U, (n : ZMod 8) ∉ A + A + A ∧
      ∀ z ∈ S n, z ≤ ⌊(23 : ℝ) / 60 * n⌋₊ → (z : ZMod 8) ∈ A) : False := by
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (show 0 < (A.erase 0).card by
    rw [Finset.card_erase_of_mem h0, hcard]
    decide)
  obtain ⟨hr₀, hrA⟩ := Finset.mem_erase.mp hr
  have hres : ∀ᶠ n : ℕ in U, ((4 : ℕ) : ZMod 8) * r = n := by
    filter_upwards [D.hS, hA] with n hn hm
    have h8 : ¬ 8 ∣ n := by
      intro h
      apply hm.1
      rw [(ZMod.natCast_eq_zero_iff n 8).mpr h]
      simpa using Finset.add_mem_add (Finset.add_mem_add h0 h0) h0
    have hn4 : (n : ZMod 8) = 4 := by
      rw [← ZMod.natCast_mod n 8, show n % 8 = 4 by omega]
      norm_num
    have hkey : ∀ q : ZMod 8, q ≠ 0 → 4 ≠ q → 4 ≠ q + q → ((4 : ℕ) : ZMod 8) * q = 4 := by
      decide +kernel
    rw [hn4]
    have hmiss := hm.1
    rw [hn4] at hmiss
    apply hkey r hr₀ <;> intro h <;> apply hmiss <;> rw [h]
    · simpa using Finset.add_mem_add (Finset.add_mem_add hrA h0) h0
    · simpa using Finset.add_mem_add (Finset.add_mem_add hrA hrA) h0
  have hs : (0 : ℝ) ≤ 23 / 60 := by norm_num
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U hs 8
  have hsum : ∑ q ∈ A, μ q = 8 * P (23 / 60) := by
    have htotal := sum_labelMass D.hP.toIsProfile hL
    push_cast at htotal
    rw [← htotal]
    refine Finset.sum_subset (Finset.subset_univ A) fun q _ hq => ?_
    refine le_antisymm ?_ (labelMass_nonneg hL q)
    by_contra! h
    obtain ⟨y, hy, -⟩ := hL.least q h
    obtain ⟨n, hn, hmem⟩ := (hA.and hy).exists
    obtain ⟨-, hcut, hyS, hyq⟩ := mem_labelMembers.mp hmem.1
    exact hq (hyq ▸ hn.2 _ hyS hcut)
  have hmass : Tendsto (fun n =>
      ((labelMembers (S n) ⌊(23 : ℝ) / 60 * n⌋₊ 8 r).card : ℝ) / n) U (𝓝 (μ r / 8)) := by
    refine ((hL.mass r).div_const 8).congr fun n => ?_
    norm_num
    ring
  have hmin := D.hP.scale.eventually (lt_mem_nhds (show 7 / 60 < a by linarith))
  have hrad := T6.labelWidth_le_radius (by decide : 0 < 8) (by decide : 2 ≤ 4) r
    (X := fun n => labelMembers (S n) ⌊(23 : ℝ) / 60 * n⌋₊ 8 r)
    (ρ := 2 / 15) (by norm_num) (θ := fun _ => 0) D.hP.le_atTop D.hP.omits hres
    (by
      filter_upwards [hmin, D.hP.le_atTop (eventually_gt_atTop 0)] with n hn hn₀ z hz
      obtain ⟨hz₀, hcut, hzS, hzr⟩ := mem_labelMembers.mp hz
      have hx : leastPositive (S n) ≤ z := Nat.sInf_le ⟨hz₀, hzS⟩
      have hu := (Nat.cast_le.mpr hcut).trans (Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg n)))
      rw [lt_div_iff₀ (Nat.cast_pos.mpr hn₀)] at hn
      have hl : (leastPositive (S n) : ℝ) ≤ z := Nat.cast_le.mpr hx
      refine ⟨hzS, hzr, ?_, ?_⟩ <;> norm_num <;> linarith)
    (by simp) hmass
  have hrest : ∑ q ∈ A.erase r, μ q ≤ 2 * (13 / 50) := by
    have hw (q : ZMod 8) (_ : q ∈ A.erase r) : μ q ≤ 13 / 50 :=
      (labelMass_le_width (by decide) D.hP hs hL q).trans (max_le (by norm_num) (by linarith))
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hrA, hcard,
      show (3 : ℕ) - 1 = 2 by decide, Nat.cast_ofNat] using Finset.sum_le_sum hw
  rw [← Finset.add_sum_erase _ μ hrA] at hsum
  norm_num at hrad
  linarith [D.hm]

/-- A saturated triple would cover the whole prefix with too few
labels. At order eight the reflection estimate replaces the
direct count of labels. -/
theorem eighth_join_large_triple {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : EighthJoinData U S P a) (ha : 18 / 145 < a)
    (hc : LongThirdCap U S P) :
    windowMass P a (min (23 / 60) (min ((1 + a) / 3) (3 * a))) ≤ a / 3 := by
  let t := min (23 / 60) (min ((1 + a) / 3) (3 * a))
  have ht : t ≤ 23 / 60 := min_le_left _ _
  have ⟨ht₁, ht₂⟩ := le_min_iff.mp
    (show t ≤ min ((1 + a) / 3) (3 * a) from min_le_right _ _)
  have hbud : 3 * t ≤ 1 + a := by linarith
  have hcover : 2 * t - 4 * a / 3 < 1 - 23 / 60 := by linarith
  have h420 := D.hS.mono fun _ hn => (by decide : 420 ∣ 4620).trans hn.1
  have hy := leastPositive_actualPeriod D.hP (by linarith)
  have hm := D.hm
  by_contra! h
  change a / 3 < windowMass P a t at h
  have hsat : a < 3 * windowMass P a t := by linarith
  rcases le_or_gt a (11 / 60) with hu | hu
  · have hta : 0 ≤ t - a := by unfold t; simp only [min_def]; split_ifs <;> linarith
    rcases le_or_gt a (2 / 15) with hu' | hu'
    · obtain ⟨e, A, he, h0, hsize, hA⟩ :=
        eighth_join_triple_cover (t := t) D (by linarith) (by linarith) hbud hcover hsat
      by_cases he8 : e = 8
      · subst e
        exact eighth_join_triple_eight D ha A h0 (by omega) hA
      have he11 : e ≠ 11 := by
        rintro rfl
        obtain ⟨n, hn, hmiss, -⟩ := (D.hS.and hA).exists
        apply hmiss
        rw [(ZMod.natCast_eq_zero_iff n 11).mpr ((by decide : 11 ∣ 4620).trans hn.1)]
        simpa using Finset.add_mem_add (Finset.add_mem_add h0 h0) h0
      have hcard : 14 * (A.card : ℝ) ≤ 5 * e := by
        exact_mod_cast (show 14 * A.card ≤ 5 * e by omega)
      have hp : P (t - a) ≤ a / 4 := by
        have hpair := hc hy (t - a) (t - a) hta hta (by linarith)
        unfold windowMass at hpair
        rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (t - a - a)
          (by linarith)] at hpair
        linarith
      have hf := tendsto_floor_mul_div D.hP.le_atTop (by norm_num : (0 : ℝ) ≤ 23 / 60)
      have hw := Row19.mul_profile_sub_le_of_labels D.hP.toIsProfile (by omega : 0 < e)
        hf (hA.mono fun _ hn => hn.2) hta (by linarith : t - a ≤ 23 / 60)
      rw [min_self, sub_self, max_self, mul_zero, add_zero, max_eq_right (by linarith)] at hw
      have hlt : 5 * (23 / 60 - (t - a)) < 14 * (P (23 / 60) - P (t - a)) := by
        have hl : 5 * (23 / 60 - (t - a)) < 14 * (1 / 12 - a / 4) := by
          unfold t
          simp only [min_def]
          split_ifs <;> linarith
        linarith
      have he' : (0 : ℝ) < e := Nat.cast_pos.mpr (by omega)
      linarith only [hw, mul_lt_mul_of_pos_left hlt he',
        mul_le_mul_of_nonneg_right hcard (show 0 ≤ 23 / 60 - (t - a) by linarith)]
    exact hsat.not_ge (T7.topTriple_le_of_cover D.hP h420 hy hbud ht hcover (by linarith)
      (by linarith) (by linarith))
  · have ht' : t = 23 / 60 := min_eq_left (le_min (by linarith) (by linarith))
    have hsmall := T7.prefix_le_of_saturated D.hP h420 hy.pos (by linarith : t ≤ 1) hbud hsat
    rw [ht', hm] at hsmall
    linarith

end Erdos361.Reciprocal
