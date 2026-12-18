module

public import Erdos361.UpperBound.Rows.Row21.PureEightQuotients
public import Erdos361.UpperBound.Rows.Row21.Wedges
import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Anchors.A15.PureWidths
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The moving pure eighth-power comparison -/

@[expose] public section

open Filter Topology
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Row21

open A15 Shared T6 Certificates Certificates.A15Powers Certificates.Row21Eight

private def EightTails (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (e b u : ℕ) (C : List ℕ) : Prop :=
  ∀ h, 2 ≤ h → ∀ r ∈ power e C h,
    ProfileTail U S (u : ZMod e) (r : ZMod e) (height (gate e b) h).val

private theorem eight_ordinary {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e b u : ℕ} {C : List ℕ} (hP : StandingProfile U S P a)
    (he : 0 < e) (hb₀ : 0 < b) (hb₁ : b < e) (hu : IsUnit (u : ZMod e))
    (ha : 7 / 205 ≤ a) (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 7 / 23)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = b)
    (htail : EightTails U S e b u C)
    (hscore : ∀ w, WidthRows (gate e b) C w →
      ((List.range e).map w).sum ≤ ((gate e b).total.val : ℝ)) : P s ≤ bound s := by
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

private theorem eleven_cores : (candidates 11 2).all (fun C => (power 11 C 8).contains 1 ||
    C == [0, 5] || C == [0, 10]) = true := by decide +kernel

private theorem eleven_five_choice : supportScoreOK (gate 11 1) [0, 5]
    [⟨0, 0, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨4, 1, 0⟩, ⟨3, 2, 0⟩, ⟨8, 1, 0⟩,
     ⟨2, 2, 0⟩, ⟨2, 1, 0⟩, ⟨3, 1, 0⟩, ⟨2, 2, 0⟩, ⟨3, 3, 0⟩] = true := by decide +kernel

private theorem eleven_ten {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {u : ℕ} (hP : StandingProfile U S P a) (hu : IsUnit (u : ZMod 11))
    (ha : 7 / 205 ≤ a) (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 7 / 23)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod 11) * (n : ZMod 11) = 1)
    (ht : EightTails U S 11 1 u [0, 10]) : P s ≤ bound s := by
  classical
  have hs : 0 ≤ s := by linarith
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP hs (by decide : 0 < 11) hu
  have htail (h r : ℕ) (hh : 2 ≤ h) (hh' : h ≤ 4) (hr : r ∈ power 11 [0, 10] h) :
      ProfileTail U S (u : ZMod 11) (r : ZMod 11) ((1039 / 8000 : ℝ) * h) := by
    have Hv : (height (gate 11 1) h).val = (1039 / 8000 : ℚ) * h := by
      interval_cases h <;> decide +kernel
    have Hr : ((height (gate 11 1) h).val : ℝ) = (1039 / 8000 : ℝ) * h := by
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
        congrArg (fun x : ℚ => (x : ℝ)) Hv
    rw [← Hr]
    exact ht h hh r hr
  have hfloor (r m h t : ℕ) (hr : r ∈ E) (hm : 0 < m) (hh : 2 ≤ h) (h4 : h ≤ 4)
      (ht : t ∈ power 11 [0, 10] h) (hmod : (m * r + t) % 11 = 1) :
      (1 - (1039 / 8000 : ℝ) * h) / m ≤ D.height r := by
    have hres : (∑ _ : Fin m, (r : ZMod 11)) + (t : ZMod 11) = 1 := by
      have hz := congrArg (fun x : ℕ => (x : ZMod 11)) hmod
      simpa only [ZMod.natCast_mod, Nat.cast_one, Nat.cast_add, Nat.cast_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hz
    have hf := first_word_ge_of_tail D hP hu (by positivity : 0 ≤ (1039 / 8000 : ℝ) * h)
      (htail h t hh h4 ht) hb (fun _ : Fin m => r) (fun _ => hr) hres
    apply (div_le_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)).mpr
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using hf
  have hsub : E ⊆ ({8, 9, 10} : Finset ℕ) := by
    intro r hr
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ioo.mp (hE hr)
    have hh := (D.height_mem r hr).2
    interval_cases r
    · have hf := hfloor 1 1 2 0 hr (by decide) (by decide) (by decide) (by decide) (by decide)
      norm_num at hf
      linarith only [hf, hh, hs₁]
    · have hf := hfloor 2 1 2 10 hr (by decide) (by decide) (by decide) (by decide) (by decide)
      norm_num at hf
      linarith only [hf, hh, hs₁]
    · have hf := hfloor 3 1 2 9 hr (by decide) (by decide) (by decide) (by decide) (by decide)
      norm_num at hf
      linarith only [hf, hh, hs₁]
    · have hf := hfloor 4 1 3 8 hr (by decide) (by decide) (by decide) (by decide) (by decide)
      norm_num at hf
      linarith only [hf, hh, hs₁]
    · have hf := hfloor 5 1 4 7 hr (by decide) (by decide) (by decide) (by decide) (by decide)
      norm_num at hf
      linarith only [hf, hh, hs₁]
    · have hf := hfloor 6 2 2 0 hr (by decide) (by decide) (by decide) (by decide) (by decide)
      norm_num at hf
      linarith only [hf, hh, hs₁]
    · have hf := hfloor 7 2 2 9 hr (by decide) (by decide) (by decide) (by decide) (by decide)
      norm_num at hf
      linarith only [hf, hh, hs₁]
    · decide
    · decide
    · decide
  let w (r : ℕ) := if r ∈ E then D.mass r else 0
  have h8 : w 8 ≤ s - 987 / 4000 := by
    by_cases hr : 8 ∈ E
    · have hf := hfloor 8 3 2 10 hr (by decide) (by decide) (by decide) (by decide) (by decide)
      norm_num at hf
      have hm := D.packing 8 hr
      rw [show w 8 = D.mass 8 from ite_eq_left hr]
      linarith only [hf, hm]
    · rw [show w 8 = 0 from ite_eq_right hr]
      linarith only [hs₀]
  have h9 : w 9 ≤ s - 1 / 5 := by
    by_cases hr : 9 ∈ E
    · have hf := hfloor 9 4 2 9 hr (by decide) (by decide) (by decide) (by decide) (by decide)
      have hf' : (2961 / 16000 : ℝ) ≤ D.height 9 := by norm_num at hf ⊢; linarith only [hf]
      have hm := width_le_symmetric D hP hs (by decide) (h := 5) (by decide) hu hb hr hf' (by decide)
      rw [show w 9 = D.mass 9 from ite_eq_left hr]
      refine hm.trans (max_le ?_ ?_)
      · norm_num
      · norm_num
        linarith only [hs₀]
    · rw [show w 9 = 0 from ite_eq_right hr]
      linarith only [hs₀]
  have h10 : w 10 ≤ s - 1 / 10 := by
    by_cases hr : 10 ∈ E
    · have hf := hfloor 10 8 2 9 hr (by decide) (by decide) (by decide) (by decide) (by decide)
      have hf' : (2961 / 32000 : ℝ) ≤ D.height 10 := by norm_num at hf ⊢; linarith only [hf]
      have hm := width_le_symmetric D hP hs (by decide) (h := 10) (by decide) hu hb hr hf' (by decide)
      rw [show w 10 = D.mass 10 from ite_eq_left hr]
      refine hm.trans (max_le ?_ ?_)
      · norm_num
      · norm_num
        linarith only [hs₀]
    · rw [show w 10 = 0 from ite_eq_right hr]
      linarith only [hs₀]
  have hz : D.mass 0 ≤ s - 7 / 205 := D.zero_mass.trans (by linarith [le_min ha (by linarith : (7 / 205 : ℝ) ≤ s)])
  have hsum : (11 : ℝ) * P s = D.mass 0 + w 8 + w 9 + w 10 := by
    change ((11 : ℕ) : ℝ) * P s = _
    rw [D.total, Finset.sum_insert (fun hz => (Nat.lt_irrefl 0) (Finset.mem_Ioo.mp (hE hz)).1)]
    have he : ∑ r ∈ E, D.mass r = ∑ r ∈ ({8, 9, 10} : Finset ℕ), w r := by
      calc
        _ = ∑ r ∈ E, w r := Finset.sum_congr rfl fun r hr => (ite_eq_left hr).symm
        _ = _ := Finset.sum_subset hsub fun r _ hr => ite_eq_right hr
    rw [he]
    norm_num [Finset.sum_insert]
    ring
  unfold bound
  by_cases hr : 8 ∈ E ∧ 9 ∈ E
  · have ht₉ : ProfileTail U S (u : ZMod 11) 9 (1039 / 4000) := by
      convert htail 2 9 (by decide) (by decide) (by decide) using 1
      norm_num
    have hword := word_width_le_of_tail D hP hu (by norm_num) ht₉ hb ![8, 8, 9]
      (by intro i; fin_cases i <;> first | exact hr.1 | exact hr.2) (by decide +kernel)
    norm_num [Fin.sum_univ_three] at hword
    rw [show w 8 = D.mass 8 from ite_eq_left hr.1] at hsum
    rw [show w 9 = D.mass 9 from ite_eq_left hr.2] at hsum h9
    linarith only [hword, hz, hsum, h9, h10]
  · rcases (not_and_or.mp hr) with hr | hr
    · rw [show w 8 = 0 from ite_eq_right hr] at hsum
      linarith only [hs₀, hz, hsum, h9, h10]
    · rw [show w 9 = 0 from ite_eq_right hr] at hsum
      linarith only [hs₀, hz, hsum, h8, h10]

/-- **The short pure-eight cap.** The ordinary scores close orders 13, 19 and 27 at `7/23`.
At order eleven one normalized core uses a word charging classes 8 and 9 at the actual cutoff. -/
theorem eighthWindowGate : EighthWindowGate := by
  intro U S P a s t hP hclass ha₀ ha₁ hs₀ hs₁ hex ht _ hbudget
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
  apply hex.not_ge
  rcases hrank with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩
  · rw [hc] at hC
    have hv := hv11 rfl
    rw [hv] at hCmiss htail htarget
    have hC' := List.all_eq_true.mp eleven_cores C hC
    simp only [Bool.or_eq_true, List.contains_iff_mem, hCmiss, beq_iff_eq, false_or] at hC'
    rcases hC' with rfl | rfl
    · exact eight_ordinary hP (by decide) (by decide) (by decide) hu ha₀ hs₀ hs₁ htarget htail
        (fun _ => supportScore_sound eleven_five_choice)
    · exact eleven_ten hP hu ha₀ hs₀ hs₁ (by simpa only [Nat.cast_one] using htarget) htail
  · rw [hc] at hC
    exact eight_ordinary hP (by decide) hv₀ hv₁ hu ha₀ hs₀ hs₁ htarget htail
      (fun _ => score13 hv₀ hv₁ hC hCmiss)
  · rw [hc] at hC
    exact eight_ordinary hP (by decide) hv₀ hv₁ hu ha₀ hs₀ hs₁ htarget htail
      (fun _ => score19 hv₀ hv₁ hC hCmiss)
  · rw [hc] at hC
    exact eight_ordinary hP (by decide) hv₀ hv₁ hu ha₀ hs₀ hs₁ htarget htail
      (fun _ => score27 hv₀ hv₁ (hv27 rfl) hC hCmiss)

end Erdos361.Row21
