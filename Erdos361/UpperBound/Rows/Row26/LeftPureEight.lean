module

public import Erdos361.UpperBound.Rows.Row26.LeftHighSix

import Erdos361.Certificates.Row26Left.PureEight
import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Anchors.A15.PureWidths
import Erdos361.UpperBound.Rows.Row2.PureEight
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The moving pure eighth-power comparison for the Apéry rectangles -/

@[expose] public section

open Filter Topology
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Row26

open A15 Shared T6 Certificates Certificates.A15Powers Certificates.Row26Left

private theorem rectangleEight_normalize (e b : Fin 28) :
    (e.val = 13 ∨ e.val = 19 ∨ e.val = 27) →
    0 < b.val → b.val < e.val → Nat.gcd 4620 e.val ∣ b.val →
    ∃ u : Fin 28, u.val.Coprime e.val ∧
      (let v := (u.val * b.val) % e.val
       ((e.val = 13 ∨ e.val = 19) ∧ v = 1) ∨ (e.val = 27 ∧ (v = 3 ∨ v = 9))) := by
  revert e b
  decide +kernel

private theorem rectangleEight_score {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {e b u slab : ℕ} {xs : List ℕ} (hP : StandingProfile U S P a)
    (he : 0 < e) (hb₀ : 0 < b) (hb₁ : b < e) (hu : IsUnit (u : ZMod e))
    (ha : 1 / 40 ≤ a) (hs : s ≤ ((rectangleEight slab e b).cutoff.val : ℝ))
    (htotal : ((rectangleEight slab e b).total.val : ℝ) ≤ e * bound s)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = b)
    (htail : ∀ h, 2 ≤ h → ∀ j ∈ power e (0 :: xs) h,
      ProfileTail U S (u : ZMod e) (j : ZMod e) (height (rectangleEight slab e b) h).val)
    (hscore : rectangleEightOK slab e b xs.length = true)
    (hxs : xs.Pairwise (· > ·)) (hbound : ∀ j ∈ xs, 0 < j ∧ j < e)
    (hmiss : b ∉ power e (0 :: xs) 8) : P s ≤ bound s := by
  classical
  have hcut : (1 / 40 : ℝ) ≤ (rectangleEight slab e b).cutoff.val := by
    by_cases h₀ : slab = 0
    · norm_num [rectangleEight, h₀, NQ.val_ofFrac]
    · by_cases h₁ : slab = 1 <;> norm_num [rectangleEight, h₀, h₁, NQ.val_ofFrac]
  have hcut₀ : 0 ≤ ((rectangleEight slab e b).cutoff.val : ℝ) := by linarith only [hcut]
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP hcut₀ he hu
  let w (i : ℕ) := if i = 0 ∨ i ∈ E then D.mass i else 0
  have hw : WidthRows (rectangleEight slab e b) (0 :: xs) w :=
    pure_widthRows_of_tails D hP hu (by simpa [rectangleEight, NQ.val_ofFrac] using ha)
      (by simpa [rectangleEight, NQ.val_ofFrac] using hcut)
      hb₀ hb₁ hb (fun h hh _ j hj => htail h hh j hj)
  have hsub : insert 0 E ⊆ Finset.range e := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact Finset.mem_range.mpr he
    · exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (hE hr)).2
  have hsum : ((List.range e).map w).sum = (e : ℝ) * P (rectangleEight slab e b).cutoff.val := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    calc
      _ = ∑ r ∈ insert 0 E, w r := (Finset.sum_subset hsub fun r _ hr =>
        ite_eq_right (fun h => hr (Finset.mem_insert.mpr h))).symm
      _ = ∑ r ∈ insert 0 E, D.mass r := Finset.sum_congr rfl fun r hr =>
        ite_eq_left (Finset.mem_insert.mp hr)
      _ = _ := D.total.symm
  have hcap := (rectangleEight_sound hscore rfl hxs hbound hmiss hw).trans htotal
  rw [hsum] at hcap
  exact (profile_monotone hP.toIsProfile hs).trans
    (le_of_mul_le_mul_left hcap (Nat.cast_pos.mpr he : (0 : ℝ) < e))

/-- The moving pure-eight window has mass at most `a/7` in the rectangle range. -/
theorem rectangleEightGate {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s t : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 11 / 36) (ha₀ : 1 / 40 ≤ a) (ha₁ : a ≤ 1 / 25)
    (hex : bound s < P s) (ht : 0 ≤ t) (hbudget : 8 * t ≤ 1 + a) :
    windowMass P a t ≤ a / 7 := by
  by_contra! hviol
  let x := fun n => leastPositive (S n)
  have ha : 0 < a := by linarith
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha
  obtain ⟨e, T, he, hT, hz, hact⟩ :=
    Row2.exists_fixedEight_of_excess hP hclass ha ht hbudget hviol
  have he₀ : 0 < e := by omega
  let _ : NeZero e := ⟨he₀.ne'⟩
  obtain ⟨b, hb⟩ := exists_eventually_eq_of_finite U (fun n => (n : ZMod e))
  obtain ⟨Q, hQ⟩ := exists_eventually_eq_of_finite U fun n =>
    (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e)
  obtain ⟨n, hbn, hQn, hn, hcn⟩ := (hb.and (hQ.and (hact.and hclass))).exists
  obtain ⟨_, _, hmiss, _, _, hrank⟩ := hn
  let Qn := (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e)
  change (n : ZMod e) ∉ sumFinset (fun _ : Fin 8 => Qn) at hmiss
  change Qn = Q at hQn
  rw [hbn, hQn] at hmiss
  change (e = 13 ∧ Qn.card = 2) ∨ (e = 19 ∧ Qn.card = 3) ∨ (e = 27 ∧ Qn.card = 4) at hrank
  rw [hQn] at hrank
  have hQ₀ : (0 : ZMod e) ∈ Q := by
    rw [← hQn]
    exact Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, by simp⟩
  have hb₀ : b ≠ 0 := by
    rintro rfl
    exact hmiss ((mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hQ₀, by simp⟩)
  have hbpos : 0 < b.val := Nat.pos_of_ne_zero (fun h => hb₀ (by
    rw [← ZMod.natCast_zmod_val b, h, Nat.cast_zero]))
  have hdiv : Nat.gcd 4620 e ∣ b.val := by
    rw [← hbn, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)).mpr ((Nat.gcd_dvd_left _ _).trans hcn.1)
  obtain ⟨u, hu, hv⟩ := rectangleEight_normalize ⟨e, by omega⟩ ⟨b.val, by have := b.val_lt; omega⟩
    he hbpos b.val_lt hdiv
  let v := (u.val * b.val) % e
  change ((e = 13 ∨ e = 19) ∧ v = 1) ∨ (e = 27 ∧ (v = 3 ∨ v = 9)) at hv
  have hv₀ : 0 < v := by omega
  have hv₁ : v < e := Nat.mod_lt _ he₀
  have hunit := (ZMod.isUnit_iff_coprime u.val e).mpr hu
  have hvb : (u.val : ZMod e) * b = (v : ZMod e) := by
    change (u.val : ZMod e) * b = ((u.val * b.val % e : ℕ) : ZMod e)
    rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val b]
  obtain ⟨xs, hlen, hxs, hbound, hlabels⟩ := power_support_list hunit hQ₀
  have hnot : v ∉ power e (0 :: xs) 8 := by
    intro hv'
    obtain ⟨r, hr, hvr⟩ := power_list_lifts hlabels 8 v hv'
    exact hmiss ((hunit.mul_left_cancel (hvr.trans hvb.symm)) ▸ hr)
  have hfixed : ∀ᶠ n in U, 0 < x n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = Q := by
    filter_upwards [hclass, hact, hQ] with n hp hn hQn
    exact ⟨hp.2, hn.2.1, hQn⟩
  have htarget : ∀ᶠ n : ℕ in U, (u.val : ZMod e) * (n : ZMod e) = v :=
    hb.mono fun _ hn => by rw [hn, hvb]
  have hcase : (e = 13 ∧ v = 1 ∧ xs.length = 1) ∨ (e = 19 ∧ v = 1 ∧ xs.length = 2) ∨
      (e = 27 ∧ v = 3 ∧ xs.length = 3) ∨ (e = 27 ∧ v = 9 ∧ xs.length = 3) := by
    rcases hrank with ⟨he, hQ⟩ | ⟨he, hQ⟩ | ⟨he, hQ⟩
    · exact Or.inl ⟨he, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨he, by omega, by omega⟩)
    · rcases hv with ⟨h, _⟩ | ⟨_, h | h⟩
      · omega
      · exact Or.inr (Or.inr (Or.inl ⟨he, h, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨he, h, by omega⟩))
  have hs (slab : ℕ) (hcut : s ≤ ((rectangleEight slab e v).cutoff.val : ℝ))
      (htot : ((rectangleEight slab e v).total.val : ℝ) ≤ e * bound s)
      (hscore : rectangleEightOK slab e v xs.length = true) : P s ≤ bound s := by
    have hpair : ((rectangleEight slab e v).pair.val : ℝ) =
        2 - (2 * (Q.card : ℝ) - 2 / 7 * e) := by
      rcases hrank with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;>
        rw [hc] <;> norm_num [rectangleEight, NQ.val_ofFrac]
    have htail :=
      eight_gate_profile_tails (g := rectangleEight slab e v) (rate := 2 / 7)
        he₀ hunit hx hP.le_atTop hT hz hfixed hlabels
        (by linarith only [hviol]) hbudget (by simpa [rectangleEight, NQ.val_ofFrac] using ha₀)
        (by simpa [rectangleEight, NQ.val_ofFrac] using ha₁)
        (by norm_num [rectangleEight, NQ.val_ofFrac]) rfl rfl hpair
        (by rcases he with rfl | rfl | rfl <;> norm_num [rectangleEight, NQ.val_ofFrac])
        (by rcases he with rfl | rfl | rfl <;> norm_num [rectangleEight, NQ.val_ofFrac])
    exact rectangleEight_score hP he₀ hv₀ hv₁ hunit ha₀ hcut htot htarget htail hscore hxs hbound hnot
  apply hex.not_ge
  rcases le_total s (303 / 1000) with hcut | hcut
  · refine hs 0 (by simpa [rectangleEight, NQ.val_ofFrac] using hcut) ?_ ?_
    · have ht : ((rectangleEight 0 e v).total.val : ℝ) = e * (3 / 55 : ℝ) := by
        norm_num [rectangleEight, NQ.val_ofFrac]
        ring
      rw [ht]
      exact mul_le_mul_of_nonneg_left (by unfold bound; linarith only [hs₀]) (Nat.cast_nonneg e)
    · rcases hcase with ⟨he, hv, hx⟩ | ⟨he, hv, hx⟩ | ⟨he, hv, hx⟩ | ⟨he, hv, hx⟩ <;>
        rw [he, hv, hx]
      · exact rectangleEight0_13
      · exact rectangleEight0_19
      · exact rectangleEight0_27_3
      · exact rectangleEight0_27_9
  · rcases le_total s (7 / 23) with hmid | hmid
    · refine hs 1 (by simpa [rectangleEight, NQ.val_ofFrac] using hmid) ?_ ?_
      · have ht : ((rectangleEight 1 e v).total.val : ℝ) = e * (89 / 1625 : ℝ) := by
          norm_num [rectangleEight, NQ.val_ofFrac]
          ring
        rw [ht]
        exact mul_le_mul_of_nonneg_left (by unfold bound; linarith only [hcut]) (Nat.cast_nonneg e)
      · rcases hcase with ⟨he, hv, hx⟩ | ⟨he, hv, hx⟩ | ⟨he, hv, hx⟩ | ⟨he, hv, hx⟩ <;>
          rw [he, hv, hx]
        · exact rectangleEight1_13
        · exact rectangleEight1_19
        · exact rectangleEight1_27_3
        · exact rectangleEight1_27_9
    · refine hs 2 (by simpa [rectangleEight, NQ.val_ofFrac] using hs₁) ?_ ?_
      · have ht : ((rectangleEight 2 e v).total.val : ℝ) = e * (33 / 598 : ℝ) := by
          norm_num [rectangleEight, NQ.val_ofFrac]
          ring
        rw [ht]
        exact mul_le_mul_of_nonneg_left (by unfold bound; linarith only [hmid]) (Nat.cast_nonneg e)
      · rcases hcase with ⟨he, hv, hx⟩ | ⟨he, hv, hx⟩ | ⟨he, hv, hx⟩ | ⟨he, hv, hx⟩ <;>
          rw [he, hv, hx]
        · exact rectangleEight2_13
        · exact rectangleEight2_19
        · exact rectangleEight2_27_3
        · exact rectangleEight2_27_9

end Erdos361.Row26
