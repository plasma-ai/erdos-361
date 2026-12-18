module

public import Erdos361.UpperBound.Rows.Row21.Basic
import all Erdos361.UpperBound.Rows.Row21.DoubledSmall
import all Erdos361.UpperBound.Rows.Row21.PureEight
import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Anchors.A15.PureWidths
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The pure eighth-power comparison at equality in Row 21

The ordinary width certificates bound the mass at 7/23 by 3/55.
The exceptional order-eleven support permits only four labels,
so its layer above three tenths cannot recover a strict deficit.
-/

@[expose] public section

open Filter Topology
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Reciprocal

open A15 Row21 Shared T6 Certificates Certificates.A15Powers Certificates.Row21Eight

private theorem wedge_eight_ordinary {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e b u : ℕ} {C : List ℕ} (hP : StandingProfile U S P a)
    (he : 0 < e) (hb₀ : 0 < b) (hb₁ : b < e) (hu : IsUnit (u : ZMod e))
    (ha : 7 / 205 ≤ a) (hs₀ : 3 / 10 < s) (hs₁ : s ≤ 7 / 23)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = b)
    (htail : EightTails U S e b u C)
    (hscore : ∀ w, WidthRows (gate e b) C w →
      ((List.range e).map w).sum ≤ ((gate e b).total.val : ℝ)) : P s < bound s := by
  have hcut : ((gate e b).cutoff.val : ℝ) = 7 / 23 := by norm_num [gate, NQ.val_ofFrac]
  have hfloor : ((gate e b).scaleLo.val : ℝ) = 7 / 205 := by norm_num [gate, NQ.val_ofFrac]
  have hcut₀ : 0 ≤ ((gate e b).cutoff.val : ℝ) := by rw [hcut]; norm_num
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP hcut₀ he hu
  let w (i : ℕ) := if i = 0 ∨ i ∈ E then D.mass i else 0
  have hw : WidthRows (gate e b) C w :=
    pure_widthRows_of_tails D hP hu (by rw [hfloor]; exact ha) (by rw [hfloor, hcut]; norm_num)
      hb₀ hb₁ hb (fun h hh _ r hr => htail h hh r hr)
  have hsub : insert 0 E ⊆ Finset.range e := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact Finset.mem_range.mpr he
    · exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (hE hr)).2
  have hsum : ((List.range e).map w).sum = (e : ℝ) * P (gate e b).cutoff.val := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    calc
      _ = ∑ r ∈ insert 0 E, w r := (Finset.sum_subset hsub fun r _ hr =>
        ite_eq_right (fun h => hr (Finset.mem_insert.mpr h))).symm
      _ = ∑ r ∈ insert 0 E, D.mass r := Finset.sum_congr rfl fun r hr =>
        ite_eq_left (Finset.mem_insert.mp hr)
      _ = _ := D.total.symm
  have h := hscore w hw
  rw [hsum, hcut] at h
  have ht : ((gate e b).total.val : ℝ) = e * (3 / 55 : ℝ) := by
    norm_num [gate, NQ.val_ofFrac]
    ring
  rw [ht] at h
  have hm := profile_monotone hP.toIsProfile hs₁
  have h := le_of_mul_le_mul_left h (Nat.cast_pos.mpr he : (0 : ℝ) < e)
  unfold bound
  linarith only [h, hm, hs₀]

private theorem wedge_eight_exception {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {u : ℕ} (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod 11)) (hs₀ : 3 / 10 < s) (hs₁ : s ≤ 7 / 23)
    (hl : P (3 / 10) < 3 / 55)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod 11) * (n : ZMod 11) = 1)
    (ht : EightTails U S 11 1 u [0, 10]) : P s < bound s := by
  classical
  obtain ⟨Q, hQ⟩ := exists_eventually_eq_of_finite U (fun n => denseLabels (S n) ⌊s * n⌋₊ 11 u)
  have havoid (r : ZMod 11) (hr : r ∈ Q) (k h : ℕ)
      (hh : 2 ≤ h) (hk : (k : ℝ) * s + (height (gate 11 1) h).val < 1)
      (htail : (1 - k * r).val ∈ power 11 [0, 10] h) : False := by
    let H : ℝ := (height (gate 11 1) h).val
    have hε : 0 < 1 - k * s - H := by dsimp [H]; linarith
    have ht' := ht h hh _ htail _ hε
    obtain ⟨n, hn, hbn, hQn, htn⟩ := (hP.omits.and (hb.and (hQ.and ht'))).exists
    rw [← hQn, denseLabels] at hr
    obtain ⟨z, hz, hz'⟩ := Finset.mem_image.mp hr
    obtain ⟨hz, hzS⟩ := Finset.mem_filter.mp hz
    have hzle : (z : ℝ) ≤ s * n :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hz).2).trans (Nat.floor_le (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hzle (Nat.cast_nonneg k)
    have hH : 0 ≤ H := Rat.cast_nonneg.mpr (NQ.val_nonneg _)
    have hkn : k * z ≤ n := by
      have hk' := mul_le_mul_of_nonneg_right (show (k : ℝ) * s ≤ 1 by linarith) (Nat.cast_nonneg n)
      exact_mod_cast (show (k : ℝ) * z ≤ n by linarith)
    have htS := htn (n - k * z) (by
      rw [Nat.cast_sub hkn, mul_sub, hbn, Nat.cast_mul, ZMod.natCast_zmod_val, ← hz']
      ring) (by rw [Nat.cast_sub hkn, Nat.cast_mul]; change (H + _) * _ ≤ _; linarith)
    apply hn
    have := (S n).add_mem htS ((S n).nsmul_mem hzS k)
    simpa only [smul_eq_mul, Nat.sub_add_cancel hkn] using this
  have hsub : Q ⊆ ({0, 8, 9, 10} : Finset (ZMod 11)) := by
    have hcases : ∀ r : ZMod 11, r ∈ ({0, 8, 9, 10} : Finset (ZMod 11)) ∨
        (1 - 1 * r).val ∈ power 11 [0, 10] 4 ∨ (1 - 2 * r).val ∈ power 11 [0, 10] 2 := by
      decide +kernel
    intro r hr
    rcases hcases r with h | h | h
    · exact h
    · exact (havoid r hr 1 4 (by decide) (by
        rw [show (height (gate 11 1) 4).val = (1039 / 2000 : ℚ) by decide +kernel]
        norm_num; linarith) (by simpa only [Nat.cast_one] using h)).elim
    · exact (havoid r hr 2 2 (by decide) (by
        rw [show (height (gate 11 1) 2).val = (1039 / 4000 : ℚ) by decide +kernel]
        norm_num; linarith) (by simpa only [Nat.cast_ofNat] using h)).elim
  have hcard : Q.card ≤ 4 := (Finset.card_le_card hsub).trans (by decide)
  have hm := mul_le_mul_of_nonneg_right (show (Q.card : ℝ) ≤ 4 by exact_mod_cast hcard)
    (sub_nonneg.mpr hs₀.le)
  have h := layer_le_support hP hu (by norm_num) hs₀.le hQ
  norm_num at h
  unfold bound
  linarith only [hl, h, hm]

/-- Below the intermediate cutoff the fifth window has mass at most a seventh
of its width whenever its eighth power fits. -/
theorem eleven_side_eight {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s t : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha₀ : 7 / 205 ≤ a) (ha₁ : a ≤ 39 / 1000) (hs₀ : 3 / 10 < s) (hs₁ : s ≤ 7 / 23)
    (hex : P s = bound s) (hl : P (3 / 10) < 3 / 55) (ht : 0 ≤ t) (hbudget : 8 * t ≤ 1 + a) :
    windowMass P a t ≤ a / 7 := by
  by_contra! hviol
  have ha : 0 < a := by linarith
  let x := fun n => leastPositive (S n)
  have hx := Row2.minimumPeriod hP (hclass.mono fun _ hn => hn.2) ha
  obtain ⟨e, T, he, hT, hz, hact⟩ := exists_fixedEight_of_excess hP hclass ha ht hbudget hviol
  have he₀ : 0 < e := by omega
  let _ : NeZero e := ⟨he₀.ne'⟩
  obtain ⟨b, hb⟩ := exists_eventually_eq_of_finite U (fun n => (n : ZMod e))
  obtain ⟨Q, hQ⟩ := exists_eventually_eq_of_finite U fun n =>
    (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e)
  obtain ⟨n, hbn, hQn, hn, hcn⟩ := (hb.and (hQ.and (hact.and hclass))).exists
  obtain ⟨_, _, hmiss, _, _, hrank⟩ := hn
  change (n : ZMod e) ∉ sumFinset (fun _ : Fin 8 =>
    (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e)) at hmiss
  rw [hbn, hQn] at hmiss
  change (e = 11 ∧ ((rowResidues (S n) (x n) (T n)).image
    (ZMod.cast : ZMod (x n) → ZMod e)).card = 2) ∨
    (e = 13 ∧ ((rowResidues (S n) (x n) (T n)).image
      (ZMod.cast : ZMod (x n) → ZMod e)).card = 2) ∨
    (e = 19 ∧ ((rowResidues (S n) (x n) (T n)).image
      (ZMod.cast : ZMod (x n) → ZMod e)).card = 3) ∨
    (e = 27 ∧ ((rowResidues (S n) (x n) (T n)).image
      (ZMod.cast : ZMod (x n) → ZMod e)).card = 4) at hrank
  rw [hQn] at hrank
  have hQ₀ : (0 : ZMod e) ∈ Q := by
    rw [← hQn]
    exact Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, by simp⟩
  have hb₀ : b ≠ 0 := by
    intro h
    apply hmiss
    rw [h]
    exact (mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hQ₀, by simp⟩
  let u : ℕ := if e = 11 then (b⁻¹).val else 1
  let v : ℕ := ((u : ZMod e) * b).val
  have hu : IsUnit (u : ZMod e) := by
    by_cases h : e = 11
    · subst e
      let : Fact (Nat.Prime 11) := ⟨by decide⟩
      have hbu : IsUnit b := isUnit_iff_ne_zero.mpr hb₀
      simpa only [u, ite_eq_left rfl, ZMod.natCast_zmod_val] using hbu.inv
    · simp [u, h]
  have hv₀ : 0 < v := by
    apply Nat.pos_of_ne_zero
    intro h
    have hb' := (ZMod.val_eq_zero ((u : ZMod e) * b)).mp h
    exact hb₀ (hu.mul_left_cancel (by simpa only [mul_zero] using hb'))
  have hv₁ : v < e := ZMod.val_lt _
  have hvb : (v : ZMod e) = (u : ZMod e) * b := ZMod.natCast_zmod_val _
  have hv27 (he : e = 27) : v % 3 = 0 := by
    subst e
    have hv : v = b.val := by simp [v, u]
    rw [hv, ← hbn, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 27)]
    exact Nat.mod_eq_zero_of_dvd ((by decide : 3 ∣ 420).trans hcn.1)
  have hv11 (he : e = 11) : v = 1 := by
    subst e
    let : Fact (Nat.Prime 11) := ⟨by decide⟩
    have hbu : IsUnit b := isUnit_iff_ne_zero.mpr hb₀
    norm_num [v, u, ZMod.inv_mul_of_unit _ hbu, ZMod.val_one_eq_one_mod]
  obtain ⟨C, hC, hlabels, hCmiss⟩ := eight_core hQ₀ rfl hu (b := v) fun r hr => by
    have hr' : r = b := hu.mul_left_cancel (hr.trans hvb)
    simpa only [hr'] using hmiss
  have hfixed : ∀ᶠ n in U, 0 < x n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = Q := by
    filter_upwards [hclass, hact, hQ] with n hc hn hQn
    exact ⟨hc.2, hn.2.1, hQn⟩
  have htarget : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = v :=
    hb.mono fun _ hn => by rw [hn, hvb]
  have hpair : ((gate e v).pair.val : ℝ) = 2 - (2 * (Q.card : ℝ) - 2 / 7 * e) := by
    rcases hrank with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;>
      rw [hc] <;> norm_num [gate, NQ.val_ofFrac]
  have htail : EightTails U S e v u C := by
    have hp₁ : 1 ≤ ((gate e v).pair.val : ℝ) := by
      rcases he with rfl | rfl | rfl | rfl <;> norm_num [gate, NQ.val_ofFrac]
    have hp₂ : ((gate e v).pair.val : ℝ) ≤ 2 := by
      rcases he with rfl | rfl | rfl | rfl <;> norm_num [gate, NQ.val_ofFrac]
    exact eight_gate_profile_tails (g := gate e v) he₀ hu hx hP.le_atTop hT hz hfixed hlabels
      (by linarith only [hviol]) hbudget (by simpa [gate, NQ.val_ofFrac] using ha₀)
      (by simpa [gate, NQ.val_ofFrac] using ha₁) (by norm_num [gate, NQ.val_ofFrac]) rfl rfl hpair hp₁ hp₂
  apply hex.not_lt
  rcases hrank with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩
  · rw [hc] at hC
    have hv := hv11 rfl
    rw [hv] at hCmiss htail htarget
    have hC' := List.all_eq_true.mp eleven_cores C hC
    simp only [Bool.or_eq_true, List.contains_iff_mem, hCmiss, beq_iff_eq, false_or] at hC'
    rcases hC' with rfl | rfl
    · exact wedge_eight_ordinary hP (by decide) (by decide) (by decide) hu ha₀ hs₀ hs₁ htarget htail
        (fun _ => supportScore_sound eleven_five_choice)
    · exact wedge_eight_exception hP hu hs₀ hs₁ hl (by simpa only [Nat.cast_one] using htarget) htail
  · rw [hc] at hC
    exact wedge_eight_ordinary hP (by decide) hv₀ hv₁ hu ha₀ hs₀ hs₁ htarget htail
      (fun _ => score13 hv₀ hv₁ hC hCmiss)
  · rw [hc] at hC
    exact wedge_eight_ordinary hP (by decide) hv₀ hv₁ hu ha₀ hs₀ hs₁ htarget htail
      (fun _ => score19 hv₀ hv₁ hC hCmiss)
  · rw [hc] at hC
    exact wedge_eight_ordinary hP (by decide) hv₀ hv₁ hu ha₀ hs₀ hs₁ htarget htail
      (fun _ => score27 hv₀ hv₁ (hv27 rfl) hC hCmiss)

end Erdos361.Reciprocal
