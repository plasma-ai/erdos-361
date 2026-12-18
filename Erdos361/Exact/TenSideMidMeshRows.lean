module

public import Erdos361.Exact.TenSideMidData
public import Erdos361.UpperBound.Rows.Row3.GapRows
import Erdos361.UpperBound.Rows.Row3.Mesh
import Erdos361.UpperBound.Rows.Row3.MeshGrowth
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical rows for the middle mesh at the order-ten switch -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal.TenMesh

open Row3 Shared
open Certificates.Row3Gap

/-- Window bounds needed by the two physical meshes. -/
structure Caps (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a : ℝ) : Prop extends TenSideMidSwitch U S P a where
  doubled : ∀ {y : ℕ → ℕ} {Y t u : ℝ}, IsActualPeriod U S y Y → 11 / 500 ≤ Y →
    0 ≤ t → 0 ≤ u → 2 * (t + u) ≤ 1 + Y → windowMass P Y t + windowMass P Y u ≤ Y / 2
  tripled : ∀ {t u : ℝ}, a ≤ 19 / 440 → 0 ≤ t → 0 ≤ u → t ≤ 67 / 220 → u ≤ 67 / 220 →
    3 * (t + u) ≤ 1 + a → windowMass P a t + windowMass P a u ≤ (24 / 67) * a
  power : ∀ {y : ℕ → ℕ} {Y t : ℝ} {h : ℕ}, IsActualPeriod U S y Y → 1 / 25 ≤ Y →
    6 ≤ h → h ≤ 9 → h * t ≤ 1 + Y → windowMass P Y t ≤ (Certificates.Row3Caps.beta h).val * Y

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} {L : Cell}

/-- The least-period tripled window bound with a charge for either cutoff above the anchor. -/
private theorem clipped {t u : ℝ} (D : Caps U S P a) (hscale : a ≤ 19 / 440)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hbudget : 3 * (t + u) ≤ 1 + a) :
    windowMass P a t + windowMass P a u ≤
      (24 / 67) * a + max 0 (t - 67 / 220) + max 0 (u - 67 / 220) := by
  let c : ℝ := 67 / 220
  have hc : 0 ≤ c := by norm_num [c]
  have hy := Row2.minimumPeriod D.hP (D.hS.mono fun _ hn => hn.2) (by linarith [D.ha])
  have hlip := (windowMassBounds U S P _ a D.hP.toIsProfile hy).2.1
  have hcut (z : ℝ) : windowMass P a z ≤
      windowMass P a (min z c) + max 0 (z - c) :=
    mesh_trim hlip (A := z) (C := c) le_rfl
  have htrim : 3 * (min t c + min u c) ≤ 1 + a :=
    (mul_le_mul_of_nonneg_left (add_le_add (min_le_left t c) (min_le_left u c)) (by norm_num)).trans hbudget
  have hpair := D.tripled hscale (le_min ht hc) (le_min hu hc)
    (min_le_right t c) (min_le_right u c) htrim
  change windowMass P a t + windowMass P a u ≤
    (24 / 67) * a + max 0 (t - c) + max 0 (u - c)
  linarith only [hpair, hcut t, hcut u]

/-- The tripled pairing of a physical donor with a window at the least period. -/
private theorem donor {bot top v : ℝ} {h : ℕ} (D : Caps U S P a) (hscale : a ≤ 19 / 440)
    (hh : 1 ≤ h) (hb : 0 ≤ bot) (hbt : bot ≤ top) (hv : 0 ≤ v)
    (hwidth : (h : ℝ) * (top - bot) ≤ a) (hbudget : 3 * ((h : ℝ) * top + v) ≤ 1 + a) :
    (h : ℝ) * (P top - P bot) + windowMass P a v ≤
      (24 / 67) * a + max 0 ((h : ℝ) * top - 67 / 220) + max 0 (v - 67 / 220) := by
  have hy := Row2.minimumPeriod D.hP (D.hS.mono fun _ hn => hn.2) (by linarith [D.ha])
  have hdonor := mesh_donor_window D.hP.toIsProfile hy hh hb hbt hwidth
  have hpair := clipped D hscale
    (mul_nonneg (Nat.cast_nonneg h) (hb.trans hbt)) hv hbudget
  linarith only [hdonor, hpair]

/-- The doubled window bound, with the exact charge for trimming a pair above its budget. -/
theorem gapPair_doubled_eq (D : Caps U S P a) (hcell : cellOK L = true) (hs : gapScale L a)
    {p : ℕ} (hp : 0 < p) (i j : ℕ) :
    gapWindow L P a i p + gapWindow L P a j p ≤
      (p : ℝ) / 2 + max 0 ((edge L (i + 1) : ℝ) + (edge L (j + 1) : ℝ) - ((nlo L : ℝ) + p) / 2) := by
  have ha := hs.1
  have hy := mesh_period D.hP ha hp
  have hY : (11 / 500 : ℝ) ≤ p * a := by
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith [mul_le_mul_of_nonneg_right hp' ha.le, hs.2.1]
  have h := mesh_trim_pair (windowMassBounds U S P _ _ D.hP.toIsProfile hy).2.1
    (A := gapCutoff L a (i + 1)) (B := gapCutoff L a (j + 1)) (C := (1 + p * a) / 2)
    (D := p * a / 2) (gapCutoff_nonneg hcell ha i) (gapCutoff_nonneg hcell ha j) (by positivity)
    (fun u v hu hv hbud => D.doubled hy hY hu hv (by linarith))
  unfold gapWindow
  rw [gapWindow_eq D.hP ha hcell, gapWindow_eq D.hP ha hcell, ← add_div, div_le_iff₀ ha]
  refine h.trans ?_
  have hm := max_mul_of_nonneg 0
    ((edge L (i + 1) : ℝ) + (edge L (j + 1) : ℝ) - ((nlo L : ℝ) + p) / 2) ha.le
  rw [add_mul, hm, zero_mul]
  apply add_le_add (le_of_eq (by ring)) (max_le_max le_rfl ?_)
  unfold gapCutoff
  nlinarith only [hs.2.2.2.1]

/-- The tripled bound at the least period, with the larger of the two total trimming costs. -/
theorem gapPair_tripled_eq (D : Caps U S P a)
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
  have hy := leastPositive_actualPeriod D.hP ha
  have hlip := (windowMassBounds U S P _ _ D.hP.toIsProfile hy).2.1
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
      apply D.tripled hs.2.2.1 (le_min hx hc) (le_min hy hc)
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
  rw [gapWindow_eq D.hP ha hcell, gapWindow_eq D.hP ha hcell, Nat.cast_one, one_mul, ← add_div, div_le_iff₀ ha]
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
theorem gapWindow_power_eq (D : Caps U S P a) (hcell : cellOK L = true) (hs : gapScale L a)
    {p h : ℕ} (hp : 0 < p) (hh₀ : 6 ≤ h) (hh₁ : h ≤ 9) (i : ℕ) :
    gapWindow L P a i p ≤ ((Certificates.Row3Caps.beta h).val : ℝ) * p +
      max 0 ((edge L (i + 1) : ℝ) - ((nlo L : ℝ) + p) / h) := by
  have ha := hs.1
  have hy := mesh_period D.hP ha hp
  have hh : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hY : (1 / 25 : ℝ) ≤ p * a := by
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have h := mul_le_mul_of_nonneg_right hp' ha.le
    rw [one_mul] at h
    exact hs.2.1.trans h
  have hcap := mesh_trim (windowMassBounds U S P _ _ D.hP.toIsProfile hy).2.1
    (A := gapCutoff L a (i + 1)) (C := (1 + p * a) / h)
    (D.power hy hY hh₀ hh₁ (by
      calc (h : ℝ) * min (gapCutoff L a (i + 1)) ((1 + p * a) / h)
          ≤ h * ((1 + p * a) / h) := mul_le_mul_of_nonneg_left (min_le_right _ _) hh.le
        _ = 1 + p * a := by field_simp))
  unfold gapWindow
  rw [gapWindow_eq D.hP ha hcell, div_le_iff₀ ha]
  refine hcap.trans ?_
  rw [add_mul, max_mul_of_nonneg _ _ ha.le, zero_mul, mul_assoc]
  apply add_le_add le_rfl (max_le_max le_rfl ?_)
  have hb : (((nlo L : ℝ) + p) / h) * a ≤ (1 + p * a) / h := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [hs.2.2.2.1]) hh.le
  unfold gapCutoff
  nlinarith only [hb]

/-- A growth row can use the doubled pairing at its dilated cutoff. -/
theorem gapGrowth_doubled_eq (D : Caps U S P a) (hcell : cellOK L = true) (hs : gapScale L a)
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
  have hpair := D.doubled (mesh_period D.hP ha hp) hY
    (mul_nonneg (Nat.cast_nonneg k) (gapCutoff_nonneg hcell ha i)) (gapCutoff_nonneg hcell ha j) hb
  unfold gapWindow
  rw [gapWindow_eq D.hP ha hcell, gapWindow_eq D.hP ha hcell, ← mul_div_assoc, ← add_div, div_le_iff₀ ha]
  nlinarith only [hgrowth, hpair]

/-- A physical donor fitting in one period can replace the first term of a tripled pair. -/
theorem gapDonor_tripled_eq (D : Caps U S P a)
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
  have hx := donor D hs.2.2.1 hh hb hbt (gapCutoff_nonneg hcell ha k) hW hB
  unfold gapWindow
  rw [gapSpan_clipped D.hP ha (hij.trans (Nat.le_succ j)), gapWindow_eq D.hP ha hcell, Nat.cast_one, one_mul,
    ← mul_div_assoc, ← add_div, div_le_iff₀ ha]
  refine hx.trans ?_
  rw [add_mul, add_mul, max_mul_of_nonneg _ _ ha.le, max_mul_of_nonneg _ _ ha.le, zero_mul]
  apply add_le_add (add_le_add le_rfl (max_le_max le_rfl ?_)) (max_le_max le_rfl ?_)
  · dsimp [top, gapCutoff]
    nlinarith only [hs.2.2.2.1]
  · dsimp [v, gapCutoff]
    nlinarith only [hs.2.2.2.1]


end Erdos361.Reciprocal.TenMesh
