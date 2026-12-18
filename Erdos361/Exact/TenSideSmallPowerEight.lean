module

public import Erdos361.Exact.TenSideSmallData
import Erdos361.Exact.ThirteenJoinRectanglesPower
import Erdos361.Certificates.A15Powers.Sound
import Erdos361.Certificates.Row26Left.PureEight
import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Anchors.A15.PureWidths
import Erdos361.UpperBound.Rows.Row2.PureEight
import all Erdos361.UpperBound.Rows.Row26.LeftPureEight
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict eighth-power estimates on the order-thirteen ramp

At the first cutoff the first slab needs a strict width bound.
The selected supports remain the same with a smaller budget.
The second and third slabs already have a strict gap above
their respective left endpoints.
-/

@[expose] public section

open Filter Topology
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Reciprocal

open A15 Row26 Shared T6 Certificates Certificates.A15Powers Certificates.Row26Left

private def firstEight (e b : ℕ) : Gate :=
  { rectangleEight 0 e b with total := NQ.ofFrac (29999999 * e) 550000000 }

set_option maxHeartbeats 0 in
private theorem firstEight_checked : (rectangleEightRows.all fun ⟨sl, e, b, xs, cs⟩ =>
    sl != 0 || supportScoreOK (firstEight e b) (0 :: xs) cs) = true := by
  decide +kernel

private theorem firstEight_sound {e b : ℕ} {xs : List ℕ}
    (h : rectangleEightOK 0 e b xs.length = true) (hxs : xs.Pairwise (· > ·))
    (hbound : ∀ x ∈ xs, 0 < x ∧ x < e) (hmiss : b ∉ power e (0 :: xs) 8) {w : ℕ → ℝ}
    (hw : WidthRows (rectangleEight 0 e b) (0 :: xs) w) :
    ((List.range e).map w).sum ≤ ((firstEight e b).total.val : ℝ) := by
  unfold rectangleEightOK at h
  have hs := mem_powerLevels hxs hbound hmiss
  rw [← eq_of_beq (Bool.and_eq_true_iff.mp h).1] at hs
  obtain ⟨⟨sl, d, c, ys, cs⟩, hr, he⟩ := List.mem_map.mp hs
  obtain ⟨hrow, hselect⟩ := List.mem_filter.mp hr
  simp only [Bool.and_eq_true, beq_iff_eq] at hselect
  change (sl = 0 ∧ d = e) ∧ c = b at hselect
  obtain ⟨⟨hs₀, hd⟩, hc⟩ := hselect
  subst sl d c
  have hcheck := List.all_eq_true.mp firstEight_checked _ hrow
  change ys = xs at he
  subst ys
  have hok : supportScoreOK (firstEight e b) (0 :: xs) cs = true := by simpa using hcheck
  have hf {r : ℕ} {f : ℝ} (hr : Floor (firstEight e b) (0 :: xs) r f) :
      Floor (rectangleEight 0 e b) (0 :: xs) r f := by
    cases hr with
    | scale => exact .scale
    | @tail h m h₀ h₁ m₀ m₁ hmem => exact .tail (h := h) (m := m) h₀ h₁ m₀ m₁ hmem
  exact supportScore_sound (w := w) hok
    ⟨fun r hr f h => hw.1 r hr f (hf h), fun r hr f h => hw.2 r hr f (hf h)⟩

private theorem ten_eight_score {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {e b u slab : ℕ} {xs : List ℕ} (hP : StandingProfile U S P a)
    (he : 0 < e) (hb₀ : 0 < b) (hb₁ : b < e) (hu : IsUnit (u : ZMod e))
    (ha : 1 / 40 ≤ a) (hs : s ≤ ((rectangleEight slab e b).cutoff.val : ℝ))
    (htotal : (if slab = 0 then (firstEight e b).total.val
      else (rectangleEight slab e b).total.val : ℚ) < (e : ℝ) * bound s)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = b)
    (htail : ∀ h, 2 ≤ h → ∀ j ∈ power e (0 :: xs) h,
      ProfileTail U S (u : ZMod e) (j : ZMod e) (height (rectangleEight slab e b) h).val)
    (hscore : rectangleEightOK slab e b xs.length = true)
    (hxs : xs.Pairwise (· > ·)) (hbound : ∀ j ∈ xs, 0 < j ∧ j < e)
    (hmiss : b ∉ power e (0 :: xs) 8) : P s < bound s := by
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
  have hcap : ((List.range e).map w).sum < (e : ℝ) * bound s := by
    refine lt_of_le_of_lt ?_ htotal
    split
    · subst slab
      exact firstEight_sound hscore hxs hbound hmiss hw
    · exact rectangleEight_sound hscore rfl hxs hbound hmiss hw
  rw [hsum] at hcap
  exact (profile_monotone hP.toIsProfile hs).trans_lt
    (lt_of_mul_lt_mul_left hcap (Nat.cast_pos.mpr he : (0 : ℝ) < e).le)

/-- Eight copies bound the moving window, including equality at `133/440`. -/
theorem ten_side_small_eight {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s t : ℝ} (D : TenSideSmallData U S P a s)
    (ha : 1 / 40 ≤ a) (hb : a ≤ 1 / 25) (ht : 0 ≤ t) (hbudget : 8 * t ≤ 1 + a) :
    windowMass P a t ≤ a / 7 := by
  rcases lt_or_ge (7 / 23) s with hs₁ | hs₁
  · exact thirteen_rectangle_eight D.hP D.hS ha hb (D.hR' hs₁) ht hbudget
  have hs₀ := D.hl
  have hP := D.hP
  have hclass := D.hS
  have ha₀ := ha
  have ha₁ := hb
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
      (htot : (if slab = 0 then (firstEight e v).total.val
        else (rectangleEight slab e v).total.val : ℚ) < (e : ℝ) * bound s)
      (hscore : rectangleEightOK slab e v xs.length = true) : P s < bound s := by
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
    exact ten_eight_score hP he₀ hv₀ hv₁ hunit ha₀ hcut htot htarget htail hscore hxs hbound hnot
  apply (show P s = bound s from D.hm).not_lt
  rcases le_or_gt s (303 / 1000) with hcut | hcut
  · refine hs 0 (by simpa [rectangleEight, NQ.val_ofFrac] using hcut) ?_ ?_
    · have ht : ((firstEight e v).total.val : ℝ) = e * (29999999 / 550000000 : ℝ) := by
        norm_num [firstEight, NQ.val_ofFrac]
        ring
      rw [ite_eq_left rfl, ht]
      exact mul_lt_mul_of_pos_left (by unfold bound; linarith only [hs₀]) (Nat.cast_pos.mpr he₀)
    · rcases hcase with ⟨he, hv, hx⟩ | ⟨he, hv, hx⟩ | ⟨he, hv, hx⟩ | ⟨he, hv, hx⟩ <;>
        rw [he, hv, hx]
      · exact rectangleEight0_13
      · exact rectangleEight0_19
      · exact rectangleEight0_27_3
      · exact rectangleEight0_27_9
  · refine hs 1 (by simpa [rectangleEight, NQ.val_ofFrac] using hs₁) ?_ ?_
    · have ht : ((rectangleEight 1 e v).total.val : ℝ) = e * (89 / 1625 : ℝ) := by
        norm_num [rectangleEight, NQ.val_ofFrac]
        ring
      rw [ite_eq_right (by decide : ¬ (1 : ℕ) = 0), ht]
      exact mul_lt_mul_of_pos_left (by unfold bound; linarith only [hcut]) (Nat.cast_pos.mpr he₀)
    · rcases hcase with ⟨he, hv, hx⟩ | ⟨he, hv, hx⟩ | ⟨he, hv, hx⟩ | ⟨he, hv, hx⟩ <;>
        rw [he, hv, hx]
      · exact rectangleEight1_13
      · exact rectangleEight1_19
      · exact rectangleEight1_27_3
      · exact rectangleEight1_27_9

end Erdos361.Reciprocal
