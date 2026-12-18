module

public import Erdos361.UpperBound.Rows.Row3.GapMesh
public import Erdos361.Certificates.Row3Caps.Checker
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row3.Mesh
import Erdos361.UpperBound.Rows.Row3.MeshDonors
import Erdos361.UpperBound.Rows.Row3.MeshLev
import Erdos361.Certificates.Row3Grid.Sound
import Erdos361.UpperBound.Rows.Row3.PowerCaps
import Erdos361.UpperBound.Rows.Row3.PurePower
import Erdos361.UpperBound.Rows.Row3.StepDoubled
import Erdos361.UpperBound.Rows.Row3.TripledWindow
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical row bounds for the middle gap -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row3

open Shared
open Certificates.Row3Gap
open Certificates.Row3Lower (cut)

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} {L : Cell}

def gapScale (L : Cell) (a : ℝ) : Prop :=
  0 < a ∧ 1 / 25 ≤ a ∧ a ≤ 19 / 440 ∧ (nlo L : ℝ) * a ≤ 1 ∧ 1 ≤ ((1 / L.lo : ℚ) : ℝ) * a

theorem gapScale_of_cell (hcell : cellOK L = true) (hlo : (L.lo : ℝ) ≤ a)
    (hhi : a ≤ (L.hi : ℝ)) : gapScale L a := by
  simp only [cellOK, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at hcell
  obtain ⟨⟨⟨⟨⟨⟨hmin, -⟩, hmax⟩, -⟩, -⟩, -⟩, -⟩ := hcell
  have hL : (2921 / 70400 : ℝ) ≤ (L.lo : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hmin
  have hH : (L.hi : ℝ) ≤ 4283 / 100000 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hmax
  have hLpos : 0 < (L.lo : ℝ) := by linarith
  have hHpos : 0 < (L.hi : ℝ) := by linarith
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
  · simpa only [nlo, Rat.cast_div, Rat.cast_one, one_div_mul_eq_div] using (div_le_one hHpos).mpr hhi
  · simpa only [Rat.cast_div, Rat.cast_one, one_div_mul_eq_div] using (one_le_div hLpos).mpr hlo

noncomputable def gapWindow (L : Cell) (P : ℝ → ℝ) (a : ℝ) (i p : ℕ) : ℝ :=
  ∑ x ∈ Finset.Ico (i + 1 - p * L.mesh) (i + 1), gapBin L P a x

noncomputable def gapSpan (L : Cell) (P : ℝ → ℝ) (a : ℝ) (i j : ℕ) : ℝ :=
  ∑ x ∈ Finset.Ico i (j + 1), gapBin L P a x

theorem gapSpan_eq {i j : ℕ} (hij : i ≤ j + 1) :
    gapSpan L P a i j = (P (gapCutoff L a (j + 1)) - P (gapCutoff L a i)) / a := by
  have hsum (k : ℕ) : (∑ x ∈ Finset.range k, gapBin L P a x) =
      P (gapCutoff L a k) / a - P (gapCutoff L a 0) / a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, gapBin]
      ring
  unfold gapSpan
  rw [Finset.sum_Ico_eq_sub _ hij, hsum, hsum]
  ring

theorem gapCutoff_nonneg (hcell : cellOK L = true) (ha : 0 < a) (i : ℕ) :
    0 ≤ gapCutoff L a (i + 1) :=
  ha.le.trans ((gapCutoff_first hcell ha.le).2.trans (gapCutoff_mono L ha.le (by omega)))

theorem gapPrefix_lev (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 60060 ∣ n)
    (hcell : cellOK L = true) (hs : gapScale L a) (i : ℕ)
    {t nlo nhi cap : Certificates.NQ}
    (ht : t.val = edge L (i + 1)) (hl : nlo.val = Certificates.Row3Gap.nlo L) (hh : nhi.val = 1 / L.lo)
    (hcap : (Certificates.Row3Grid.levCap t nlo nhi).val ≤ cap.val) :
    gapSpan L P a 0 i ≤ (cap.val : ℝ) := by
  have ha := hs.1
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  rw [gapSpan_eq (Nat.zero_le _), hzero _ (gapCutoff_first hcell ha.le).1, sub_zero]
  have ht₁ : (1 : ℝ) ≤ (t.val : ℝ) := by
    have h := (gapCutoff_first hcell ha.le).2.trans (gapCutoff_mono L ha.le (show 1 ≤ i + 1 by omega))
    apply (le_of_mul_le_mul_right ?_ ha)
    simpa only [gapCutoff, ht, one_mul] using h
  apply (Certificates.Row3Grid.levCap_sound ?_).trans (by exact_mod_cast hcap)
  rw [hl, hh, ht]
  exact mesh_levFacts hP hclass ha (by simpa only [ht] using ht₁) hs.2.2.2.1 hs.2.2.2.2

/-- The doubled window bound, with the exact charge for trimming a pair above its budget. -/
theorem gapPair_doubled (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 60060 ∣ n)
    (hex : 3 / 55 < P (67 / 220)) (hcell : cellOK L = true) (hs : gapScale L a)
    {p : ℕ} (hp : 0 < p) (i j : ℕ) :
    gapWindow L P a i p + gapWindow L P a j p ≤
      (p : ℝ) / 2 + max 0 ((edge L (i + 1) : ℝ) + (edge L (j + 1) : ℝ) - ((nlo L : ℝ) + p) / 2) := by
  have ha := hs.1
  have hy := mesh_period hP ha hp
  have hY : (11 / 500 : ℝ) ≤ p * a := by
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith [mul_le_mul_of_nonneg_right hp' ha.le, hs.2.1]
  have h := mesh_trim_pair (windowMassBounds U S P _ _ hP.toIsProfile hy).2.1
    (A := gapCutoff L a (i + 1)) (B := gapCutoff L a (j + 1)) (C := (1 + p * a) / 2)
    (D := p * a / 2) (gapCutoff_nonneg hcell ha i) (gapCutoff_nonneg hcell ha j) (by positivity)
    (fun u v hu hv hbud => step_doubled_pair hP (by linarith [hs.2.1]) hy hY hclass hex hu hv (by linarith))
  unfold gapWindow
  rw [gapWindow_eq hP ha hcell, gapWindow_eq hP ha hcell, ← add_div, div_le_iff₀ ha]
  refine h.trans ?_
  have hm := max_mul_of_nonneg 0
    ((edge L (i + 1) : ℝ) + (edge L (j + 1) : ℝ) - ((nlo L : ℝ) + p) / 2) ha.le
  rw [add_mul, hm, zero_mul]
  apply add_le_add (le_of_eq (by ring)) (max_le_max le_rfl ?_)
  unfold gapCutoff
  nlinarith only [hs.2.2.2.1]

/-- The tripled bound at the least period, with the larger of the two total trimming costs. -/
theorem gapPair_tripled (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) (hex : 3 / 55 < P (67 / 220))
    (hcell : cellOK L = true) (hs : gapScale L a) (i j : ℕ) :
    gapWindow L P a i 1 + gapWindow L P a j 1 ≤ (24 / 67 : ℝ) +
      max (max 0 ((edge L (i + 1) : ℝ) - (67 / 220) * (nlo L : ℝ)) +
           max 0 ((edge L (j + 1) : ℝ) - (67 / 220) * (nlo L : ℝ)))
        ((edge L (i + 1) : ℝ) + (edge L (j + 1) : ℝ) - ((nlo L : ℝ) + 1) / 3) := by
  have ha := hs.1
  let t := gapCutoff L a (i + 1)
  let u := gapCutoff L a (j + 1)
  let c : ℝ := 67 / 220
  let t' := min t c
  let u' := min u c
  have ht := gapCutoff_nonneg hcell ha i
  have hu := gapCutoff_nonneg hcell ha j
  have hc : 0 ≤ c := by norm_num [c]
  have hy := leastPositive_actualPeriod hP ha
  have hlip := (windowMassBounds U S P _ _ hP.toIsProfile hy).2.1
  have hlip' (x y : ℝ) (hxy : x ≤ y) :
      windowMass P a (min y c) - windowMass P a (min x c) ≤ y - x := by
    have h := hlip _ _ (min_le_min_right c hxy)
    rcases le_total x c with hx | hx
    · rw [min_eq_left hx] at h ⊢
      exact h.trans (sub_le_sub_right (min_le_left y c) _)
    · rw [min_eq_right hx, min_eq_right (hx.trans hxy), sub_self]
      exact sub_nonneg.mpr hxy
  have hpair := mesh_trim_pair hlip' (A := t') (B := u') (C := (1 + a) / 3)
    (D := (24 / 67) * a) (le_min ht hc) (le_min hu hc) (by positivity) (by
      intro x y hx hy hxy
      apply tripled_window hP hclass ha hs.2.2.1 hex (le_min hx hc) (le_min hy hc)
        (min_le_right _ _) (min_le_right _ _)
      linarith [min_le_left x c, min_le_left y c])
  have ht' : t' ≤ c := min_le_right _ _
  have hu' : u' ≤ c := min_le_right _ _
  rw [min_eq_left ht', min_eq_left hu'] at hpair
  have hp₁ := hlip t' t (min_le_left _ _)
  have hp₂ := hlip u' u (min_le_left _ _)
  have hover (z : ℝ) : z - min z c = max 0 (z - c) := by
    rcases le_total z c with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), sub_self]
    · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
  have hpay : windowMass P a t + windowMass P a u ≤
      (24 / 67) * a + max ((t - t') + (u - u')) (t + u - (1 + a) / 3) := by
    rcases le_total (t' + u') ((1 + a) / 3) with h | h
    · rw [max_eq_left (by linarith)] at hpair
      linarith [le_max_left ((t - t') + (u - u')) (t + u - (1 + a) / 3)]
    · rw [max_eq_right (by linarith)] at hpair
      linarith [le_max_right ((t - t') + (u - u')) (t + u - (1 + a) / 3)]
  unfold gapWindow
  rw [gapWindow_eq hP ha hcell, gapWindow_eq hP ha hcell, Nat.cast_one, one_mul, ← add_div, div_le_iff₀ ha]
  refine hpay.trans ?_
  rw [add_mul, max_mul_of_nonneg _ _ ha.le, add_mul]
  apply add_le_add le_rfl (max_le_max ?_ ?_)
  · dsimp [t', u']
    rw [hover, hover, max_mul_of_nonneg _ _ ha.le, max_mul_of_nonneg _ _ ha.le, zero_mul]
    apply add_le_add <;> apply max_le_max le_rfl <;>
      dsimp [t, u, c, gapCutoff] <;> nlinarith [hs.2.2.2.1]
  · dsimp [t, u, gapCutoff]
    nlinarith only [hs.2.2.2.1]

/-- A physical power cap pays exactly the excess of the upper mesh edge over its budget. -/
theorem gapWindow_power (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 60060 ∣ n)
    (hex : 3 / 55 < P (67 / 220)) (hcell : cellOK L = true) (hs : gapScale L a)
    {p h : ℕ} (hp : 0 < p) (hh₀ : 6 ≤ h) (hh₁ : h ≤ 9) (i : ℕ) :
    gapWindow L P a i p ≤ ((Certificates.Row3Caps.beta h).val : ℝ) * p +
      max 0 ((edge L (i + 1) : ℝ) - ((nlo L : ℝ) + p) / h) := by
  have ha := hs.1
  have hy := mesh_period hP ha hp
  have hh : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hY : (1 / 25 : ℝ) ≤ p * a := by
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have h := mul_le_mul_of_nonneg_right hp' ha.le
    rw [one_mul] at h
    exact hs.2.1.trans h
  have hcap := mesh_trim (windowMassBounds U S P _ _ hP.toIsProfile hy).2.1
    (A := gapCutoff L a (i + 1)) (C := (1 + p * a) / h)
    (power_cap hP hs.2.1 hy hY hclass hex hh₀ hh₁ (by
      calc (h : ℝ) * min (gapCutoff L a (i + 1)) ((1 + p * a) / h)
          ≤ h * ((1 + p * a) / h) := mul_le_mul_of_nonneg_left (min_le_right _ _) hh.le
        _ = 1 + p * a := by field_simp))
  unfold gapWindow
  rw [gapWindow_eq hP ha hcell, div_le_iff₀ ha]
  refine hcap.trans ?_
  rw [add_mul, max_mul_of_nonneg _ _ ha.le, zero_mul, mul_assoc]
  apply add_le_add le_rfl (max_le_max le_rfl ?_)
  have hb : (((nlo L : ℝ) + p) / h) * a ≤ (1 + p * a) / h := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [hs.2.2.2.1]) hh.le
  unfold gapCutoff
  nlinarith only [hb]

/-- A pure power uses the smaller of its last window and the part above the minimum. -/
theorem gapWindow_pure (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 60060 ∣ n)
    (hcell : cellOK L = true) (hs : gapScale L a) {p h : ℕ} (hp : 0 < p) (hh : 2 ≤ h) (i : ℕ)
    (hbudget : (h : ℚ) * edge L (i + 1) ≤ nlo L + p) :
    gapWindow L P a i p ≤ max ((p : ℝ) / h)
      ((pureCap h : ℝ) * min (p : ℝ) ((edge L (i + 1) : ℝ) - 1)) := by
  have ha := hs.1
  have hy := mesh_period hP ha hp
  have hb : (h : ℝ) * gapCutoff L a (i + 1) ≤ 1 + p * a := by
    have h := (Rat.cast_le (K := ℝ)).mpr hbudget
    push_cast at h
    unfold gapCutoff
    nlinarith only [mul_le_mul_of_nonneg_right h ha.le, hs.2.2.2.1]
  have hl := (gapCutoff_first hcell ha.le).2.trans (gapCutoff_mono L ha.le (show 1 ≤ i + 1 by omega))
  have hpower := pure_power_cap hP hy hclass hh hl hb
  unfold gapWindow
  rw [gapWindow_eq hP ha hcell, div_le_iff₀ ha, max_mul_of_nonneg _ _ ha.le]
  rw [show ((p : ℝ) / h) * a = (p : ℝ) * a / (h : ℝ) by ring,
    mul_assoc, min_mul_of_nonneg _ _ ha.le, sub_mul, one_mul]
  change windowMass P (p * a) (gapCutoff L a (i + 1)) ≤
    max (p * a / h) ((pureCap h : ℝ) * min (p * a) (gapCutoff L a (i + 1) - a))
  exact hpower

/-- The left edge of a donor interval is truncated at the least scale. -/
theorem gapSpan_clipped (hP : StandingProfile U S P a) (ha : 0 < a) {i j : ℕ} (hij : i ≤ j + 1) :
    gapSpan L P a i j =
      (P (gapCutoff L a (j + 1)) - P (max 1 (edge L i : ℝ) * a)) / a := by
  rw [gapSpan_eq hij, max_mul_of_nonneg _ _ ha.le, one_mul, ← gapCutoff]
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  rcases le_total a (gapCutoff L a i) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, hzero _ h, hzero _ le_rfl]

/-- A fixed-index branch bounds each bin below the selected projected power cutoff. -/
theorem gapBin_fixed (hP : StandingProfile U S P a) (hcell : cellOK L = true) (ha : 0 < a)
    {w : Certificates.Row3Lower.Power} (hh : 2 ≤ w.arity)
    (hfixed : GapPowerHolds L P a (w, true)) {i : ℕ} (hi : i ≤ w.index) :
    gapBin L P a i ≤ (pureCap w.arity : ℝ) * (siteCap L i : ℝ) := by
  obtain ⟨e, c, h⟩ := hfixed
  let bot := max 1 (edge L i : ℝ) * a
  let top := gapCutoff L a (i + 1)
  have hb : 0 ≤ bot := mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)) ha.le
  have hbt : bot ≤ top := by
    dsimp [bot, top]
    rw [max_mul_of_nonneg _ _ ha.le, one_mul, ← gapCutoff]
    exact max_le ((gapCutoff_first hcell ha.le).2.trans (gapCutoff_mono L ha.le (by omega)))
      (gapCutoff_mono L ha.le (Nat.le_succ i))
  have ht := gapCutoff_mono L ha.le (Nat.succ_le_succ hi)
  have hd := h.density bot top hb hbt ht
  have he : (0 : ℝ) < e := by exact_mod_cast h.order_pos
  have hc := mul_le_mul_of_nonneg_right (h.pure_rank hh) (sub_nonneg.mpr hbt)
  have hw : top - bot = (siteCap L i : ℝ) * a := by
    simp only [top, bot, gapCutoff, siteCap, Rat.cast_sub, Rat.cast_max, Rat.cast_one, sub_mul]
  have hg : gapBin L P a i = (P top - P bot) / a := by
    have he := gapSpan_clipped (L := L) (i := i) (j := i) hP ha (Nat.le_succ i)
    simpa [gapSpan, Finset.sum_Ico_eq_sum_range] using he
  rw [hg, div_le_iff₀ ha]
  apply (mul_le_mul_iff_of_pos_right he).mp
  calc
    (P top - P bot) * e ≤ c * (top - bot) := hd
    _ ≤ ((pureCap w.arity : ℝ) * e) * (top - bot) := hc
    _ = ((pureCap w.arity : ℝ) * (siteCap L i : ℝ) * a) * e := by rw [hw]; ring

/-- A diverging-index branch gives the reciprocal-arity window bound. -/
theorem gapWindow_diverging (hP : StandingProfile U S P a) (hcell : cellOK L = true)
    (ha : 0 < a) {w : Certificates.Row3Lower.Power} (hh : 0 < w.arity)
    (hlarge : GapPowerHolds L P a (w, false)) :
    gapWindow L P a w.index w.period ≤ (w.period : ℝ) / w.arity := by
  have h : (w.arity : ℝ) * windowMass P (w.period * a) (gapCutoff L a (w.index + 1)) ≤ w.period * a :=
    hlarge.1
  have hh' : (0 : ℝ) < w.arity := by exact_mod_cast hh
  unfold gapWindow
  rw [gapWindow_eq hP ha hcell, div_le_iff₀ ha, div_mul_eq_mul_div, le_div_iff₀ hh']
  nlinarith only [h]

/-- A projected growth row transfers the dilated cutoff to a covering mesh edge. -/
theorem gapWindow_growth (hP : StandingProfile U S P a) (hcell : cellOK L = true)
    (ha : 0 < a) {p i j k : ℕ} (hp : 0 < p)
    (hend : (k : ℚ) * edge L (i + 1) ≤ edge L (j + 1)) {loss : ℝ}
    (hgrowth : (k : ℝ) * windowMass P (p * a) (gapCutoff L a (i + 1)) ≤
      windowMass P (p * a) ((k : ℝ) * gapCutoff L a (i + 1)) + loss * a) :
    (k : ℝ) * gapWindow L P a i p - gapWindow L P a j p ≤ loss := by
  have hy := mesh_period hP ha hp
  have hend' : (k : ℝ) * gapCutoff L a (i + 1) ≤ gapCutoff L a (j + 1) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hend
    push_cast at h
    unfold gapCutoff
    nlinarith only [mul_le_mul_of_nonneg_right h ha.le]
  have hmono := (windowMassBounds U S P _ _ hP.toIsProfile hy).1 hend'
  unfold gapWindow
  rw [gapWindow_eq hP ha hcell, gapWindow_eq hP ha hcell, ← mul_div_assoc, ← sub_div, div_le_iff₀ ha]
  linarith only [hgrowth, hmono]

/-- The diverging-index branch provides the same growth row with zero loss. -/
theorem gapGrowth_diverging {w : Certificates.Row3Lower.Power} {k : ℕ}
    (hlarge : GapPowerHolds L P a (w, false)) (hk : 1 ≤ k) (hkh : k ≤ w.arity) :
    (k : ℝ) * windowMass P (w.period * a) (gapCutoff L a (w.index + 1)) ≤
      windowMass P (w.period * a) ((k : ℝ) * gapCutoff L a (w.index + 1)) + 0 * a := by
  simpa only [zero_mul, add_zero] using hlarge.2 k hk hkh

/-- A growth row can use the doubled pairing at its dilated cutoff. -/
theorem gapGrowth_doubled (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 60060 ∣ n)
    (hex : 3 / 55 < P (67 / 220)) (hcell : cellOK L = true) (hs : gapScale L a)
    {p i j k : ℕ} (hp : 0 < p) (hbud : 2 * ((k : ℚ) * edge L (i + 1) + edge L (j + 1)) ≤ nlo L + p)
    {loss : ℝ}
    (hgrowth : (k : ℝ) * windowMass P (p * a) (gapCutoff L a (i + 1)) ≤
      windowMass P (p * a) ((k : ℝ) * gapCutoff L a (i + 1)) + loss * a) :
    (k : ℝ) * gapWindow L P a i p + gapWindow L P a j p ≤ (p : ℝ) / 2 + loss := by
  have ha := hs.1
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hY : (11 / 500 : ℝ) ≤ p * a := by
    nlinarith [mul_le_mul_of_nonneg_right hp' ha.le, hs.2.1]
  have hb : 2 * ((k : ℝ) * gapCutoff L a (i + 1) + gapCutoff L a (j + 1)) ≤ 1 + p * a := by
    have h := (Rat.cast_le (K := ℝ)).mpr hbud
    push_cast at h
    unfold gapCutoff
    nlinarith only [mul_le_mul_of_nonneg_right h ha.le, hs.2.2.2.1]
  have hpair := step_doubled_pair hP (by linarith [hs.2.1]) (mesh_period hP ha hp) hY hclass hex
    (mul_nonneg (Nat.cast_nonneg k) (gapCutoff_nonneg hcell ha i)) (gapCutoff_nonneg hcell ha j) hb
  unfold gapWindow
  rw [gapWindow_eq hP ha hcell, gapWindow_eq hP ha hcell, ← mul_div_assoc, ← add_div, div_le_iff₀ ha]
  nlinarith only [hgrowth, hpair]

/-- A physical donor fitting in one period can replace the first term of a tripled pair. -/
theorem gapDonor_tripled (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) (hex : 3 / 55 < P (67 / 220))
    (hcell : cellOK L = true) (hs : gapScale L a) {i j k h : ℕ}
    (hh : 1 ≤ h) (hij : i ≤ j)
    (hwidth : (h : ℚ) * (edge L (j + 1) - max 1 (edge L i)) ≤ 1)
    (hbudget : 3 * ((h : ℚ) * edge L (j + 1) + edge L (k + 1)) ≤ nlo L + 1) :
    (h : ℝ) * gapSpan L P a i j + gapWindow L P a k 1 ≤ (24 / 67 : ℝ) +
      max 0 ((h : ℝ) * (edge L (j + 1) : ℝ) - 67 / 220 * (nlo L : ℝ)) +
      max 0 ((edge L (k + 1) : ℝ) - 67 / 220 * (nlo L : ℝ)) := by
  have ha := hs.1
  let bot := max 1 (edge L i : ℝ) * a
  let top := gapCutoff L a (j + 1)
  let v := gapCutoff L a (k + 1)
  have hb : 0 ≤ bot := mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)) ha.le
  have hbt : bot ≤ top := by
    dsimp [bot, top]
    rw [max_mul_of_nonneg _ _ ha.le, one_mul, ← gapCutoff]
    exact max_le ((gapCutoff_first hcell ha.le).2.trans (gapCutoff_mono L ha.le (by omega)))
      (gapCutoff_mono L ha.le (by omega))
  have hW : (h : ℝ) * (top - bot) ≤ a := by
    have h := (Rat.cast_le (K := ℝ)).mpr hwidth
    push_cast at h
    dsimp [top, bot, gapCutoff]
    nlinarith only [mul_le_mul_of_nonneg_right h ha.le]
  have hB : 3 * ((h : ℝ) * top + v) ≤ 1 + a := by
    have h := (Rat.cast_le (K := ℝ)).mpr hbudget
    push_cast at h
    dsimp [top, v, gapCutoff]
    nlinarith only [mul_le_mul_of_nonneg_right h ha.le, hs.2.2.2.1]
  have hx := mesh_donor_tripled hP hclass ha hs.2.2.1 hex hh hb hbt (gapCutoff_nonneg hcell ha k) hW hB
  unfold gapWindow
  rw [gapSpan_clipped hP ha (hij.trans (Nat.le_succ j)), gapWindow_eq hP ha hcell, Nat.cast_one, one_mul,
    ← mul_div_assoc, ← add_div, div_le_iff₀ ha]
  refine hx.trans ?_
  rw [add_mul, add_mul, max_mul_of_nonneg _ _ ha.le, max_mul_of_nonneg _ _ ha.le, zero_mul]
  apply add_le_add (add_le_add le_rfl (max_le_max le_rfl ?_)) (max_le_max le_rfl ?_)
  · dsimp [top, gapCutoff]
    nlinarith only [hs.2.2.2.1]
  · dsimp [v, gapCutoff]
    nlinarith only [hs.2.2.2.1]

end Erdos361.Row3
