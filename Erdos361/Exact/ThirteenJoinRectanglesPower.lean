module

public import Erdos361.UpperBound.Rows.Row26.Basic
import all Erdos361.UpperBound.Rows.Row26.G27RectanglePowers
import all Erdos361.UpperBound.Rows.Row26.LeftPureEight
import Erdos361.Certificates.Row26Left.PureEight
import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Anchors.A15.PureWidths
import Erdos361.UpperBound.Rows.Row2.PureEight
import Erdos361.UpperBound.Rows.T5b.Sevenfold
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Power bounds in the last rectangles at eleven thirty-sixths -/

@[expose] public section

open Filter Topology
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Reciprocal

open A15 G27 Row26 Shared T6 Certificates Certificates.A15Powers Certificates.Row26Left

/-- The first small sevenfold row uses the sixth displaced window. -/
theorem thirteen_rectangle_seven_early {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (ha₀ : 7 / 250 ≤ a) (ha₁ : a ≤ 3 / 100) (hex : 33 / 598 < P (11 / 36))
    (ht : 0 ≤ t) (htcap : t ≤ 619 / 4500) (hbudget : 7 * t ≤ 1 + a) :
    windowMass P a t ≤ (4 / 25) * a := by
  have h := T5b.sevenfoldGate rectangleSevenEarly_ok hP hclass
    (by simpa [rectangleSevenEarly, NQ.val_ofFrac] using ha₀)
    (by simpa [rectangleSevenEarly, NQ.val_ofFrac] using ha₁)
    (by simpa [rectangleSevenEarly, NQ.val_ofFrac] using hex)
    ht (by simpa [rectangleSevenEarly, NQ.val_ofFrac] using htcap) hbudget
    (fun _ _ _ he => by simp [rectangleSevenEarly] at he)
  norm_num [rectangleSevenEarly] at h
  linarith

/-- The later sevenfold rows use the fourth or a smaller displaced window. -/
theorem thirteen_rectangle_seven_late {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (ha₀ : 77 / 2000 ≤ a) (ha₁ : a ≤ 1 / 25) (hex : 33 / 598 < P (11 / 36))
    (ht : 0 ≤ t) (htcap : t ≤ 341 / 2250) (hbudget : 7 * t ≤ 1 + a) :
    windowMass P a t ≤ (4 / 25) * a := by
  have h := T5b.sevenfoldGate rectangleSevenLate_ok hP hclass
    (by simpa [rectangleSevenLate, NQ.val_ofFrac] using ha₀)
    (by simpa [rectangleSevenLate, NQ.val_ofFrac] using ha₁)
    (by simpa [rectangleSevenLate, NQ.val_ofFrac] using hex)
    ht (by simpa [rectangleSevenLate, NQ.val_ofFrac] using htcap) hbudget
    (fun _ _ _ he => by simp [rectangleSevenLate] at he)
  norm_num [rectangleSevenLate] at h
  linarith

/-- The third slab bounds the entire prefix by 33/598 under a strict violation. -/
theorem thirteen_rectangle_eight {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (ha₀ : 1 / 40 ≤ a) (ha₁ : a ≤ 1 / 25) (hex : 33 / 598 < P (11 / 36))
    (ht : 0 ≤ t) (hbudget : 8 * t ≤ 1 + a) : windowMass P a t ≤ a / 7 := by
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
  have hscore : rectangleEightOK 2 e v xs.length = true := by
    rcases hcase with ⟨he, hv, hx⟩ | ⟨he, hv, hx⟩ | ⟨he, hv, hx⟩ | ⟨he, hv, hx⟩ <;>
      rw [he, hv, hx]
    · exact rectangleEight2_13
    · exact rectangleEight2_19
    · exact rectangleEight2_27_3
    · exact rectangleEight2_27_9
  have hpair : ((rectangleEight 2 e v).pair.val : ℝ) =
      2 - (2 * (Q.card : ℝ) - 2 / 7 * e) := by
    rcases hrank with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;>
      rw [hc] <;> norm_num [rectangleEight, NQ.val_ofFrac]
  have htail :=
    eight_gate_profile_tails (g := rectangleEight 2 e v) (rate := 2 / 7)
      he₀ hunit hx hP.le_atTop hT hz hfixed hlabels
      (by linarith only [hviol]) hbudget (by simpa [rectangleEight, NQ.val_ofFrac] using ha₀)
      (by simpa [rectangleEight, NQ.val_ofFrac] using ha₁)
      (by norm_num [rectangleEight, NQ.val_ofFrac]) rfl rfl hpair
      (by rcases he with rfl | rfl | rfl <;> norm_num [rectangleEight, NQ.val_ofFrac])
      (by rcases he with rfl | rfl | rfl <;> norm_num [rectangleEight, NQ.val_ofFrac])
  have hcut : ((rectangleEight 2 e v).cutoff.val : ℝ) = 11 / 36 := by
    norm_num [rectangleEight, NQ.val_ofFrac]
  have htot : ((rectangleEight 2 e v).total.val : ℝ) = e * (33 / 598 : ℝ) := by
    norm_num [rectangleEight, NQ.val_ofFrac]
    ring
  have hcut₀ : 0 ≤ ((rectangleEight 2 e v).cutoff.val : ℝ) := by rw [hcut]; norm_num
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP hcut₀ he₀ hunit
  let w (i : ℕ) := if i = 0 ∨ i ∈ E then D.mass i else 0
  have hw : WidthRows (rectangleEight 2 e v) (0 :: xs) w :=
    pure_widthRows_of_tails D hP hunit (by simpa [rectangleEight, NQ.val_ofFrac] using ha₀)
      (by norm_num [rectangleEight, NQ.val_ofFrac])
      hv₀ hv₁ htarget (fun h hh _ j hj => htail h hh j hj)
  have hsub : insert 0 E ⊆ Finset.range e := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact Finset.mem_range.mpr he₀
    · exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (hE hr)).2
  have hsum : ((List.range e).map w).sum = (e : ℝ) * P (rectangleEight 2 e v).cutoff.val := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    calc
      _ = ∑ r ∈ insert 0 E, w r := (Finset.sum_subset hsub fun r _ hr =>
        ite_eq_right (fun h => hr (Finset.mem_insert.mpr h))).symm
      _ = ∑ r ∈ insert 0 E, D.mass r := Finset.sum_congr rfl fun r hr =>
        ite_eq_left (Finset.mem_insert.mp hr)
      _ = _ := D.total.symm
  have hcap := rectangleEight_sound hscore rfl hxs hbound hnot hw
  rw [hsum, hcut, htot] at hcap
  exact hex.not_ge (le_of_mul_le_mul_left hcap (Nat.cast_pos.mpr he₀ : (0 : ℝ) < e))

end Erdos361.Reciprocal
