module

public import Erdos361.Certificates.Row24UpperPacking.Bridge
public import Erdos361.Certificates.Row24UpperPacking.CornerCaps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Soundness of the named corner caps -/

@[expose] public section

namespace Erdos361.Certificates.Row24UpperPacking

open Row24Signed (Form)
open Erdos361.Row24 (UpperPackingDeficit packingTrim packingTrimCost)

private theorem endpoints_le {s l r C D : ℝ} (hl : l ≤ s) (hr : s ≤ r) (hlr : l < r)
    (h₀ : 0 ≤ C * l + D) (h₁ : 0 ≤ C * r + D) : 0 ≤ C * s + D := by
  have hlin : (r - s) * (C * l + D) + (s - l) * (C * r + D) =
      (r - l) * (C * s + D) := by ring
  exact nonneg_of_mul_nonneg_right (hlin ▸ add_nonneg
    (mul_nonneg (sub_nonneg.mpr hr) h₀) (mul_nonneg (sub_nonneg.mpr hl) h₁)) (sub_pos.mpr hlr)

theorem corners_sound {c : Cell} {a s : ℝ} {f : Form} (hbox : c.Contains a s)
    (hs : c.s₀ < c.s₁) (h : c.cornersOK f = true) : 0 ≤ f.val (packingPoint a s 0) := by
  have hlr : (c.s₀ : ℝ) < c.s₁ := by exact_mod_cast hs
  let m₀ : ℚ := (c.lo₁ - c.lo₀) / (c.s₁ - c.s₀)
  let m₁ : ℚ := (c.hi₁ - c.hi₀) / (c.s₁ - c.s₀)
  let L : ℝ → ℝ := fun t => (m₀ : ℝ) * (t - c.s₀) + c.lo₀
  let H : ℝ → ℝ := fun t => (m₁ : ℝ) * (t - c.s₀) + c.hi₀
  have hs₀ : (c.s₀ : ℝ) ≤ s := by
    have h : 0 ≤ ((Row24Signed.cutoff).sub (.const c.s₀)).val (packingPoint a s 0) :=
      hbox _ (by simp [Cell.trapezoidRows])
    simpa [packingPoint, sub_nonneg] using h
  have hs₁ : s ≤ (c.s₁ : ℝ) := by
    have h : 0 ≤ ((Form.const c.s₁).sub Row24Signed.cutoff).val (packingPoint a s 0) :=
      hbox _ (by simp [Cell.trapezoidRows])
    simpa [packingPoint, sub_nonneg] using h
  have ha₀ : L s ≤ a := by
    have h : 0 ≤ (Row24Signed.least.sub ((Row24Signed.cutoff.smul m₀).add
        (.const (c.lo₀ - m₀ * c.s₀)))).val (packingPoint a s 0) :=
      hbox _ (by simp [Cell.trapezoidRows, m₀])
    simp [packingPoint, Rat.cast_sub, Rat.cast_mul] at h
    dsimp [L]
    linarith
  have ha₁ : a ≤ H s := by
    have h : 0 ≤ (((Row24Signed.cutoff.smul m₁).add (.const (c.hi₀ - m₁ * c.s₀))).sub
        Row24Signed.least).val (packingPoint a s 0) := hbox _ (by simp [Cell.trapezoidRows, m₁])
    simp [packingPoint, Rat.cast_sub, Rat.cast_mul] at h
    dsimp [H]
    linarith
  have hm₁ : L c.s₁ = c.lo₁ := by
    dsimp [L, m₀]
    push_cast
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hlr.ne')]
    ring
  have hn₁ : H c.s₁ = c.hi₁ := by
    dsimp [H, m₁]
    push_cast
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hlr.ne')]
    ring
  simp only [Cell.cornersOK, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨hll, hhl, hlr', hhr⟩ := h
  let F (x t : ℝ) := (f.ca : ℝ) * x + (f.cs : ℝ) * t + f.c₀
  have hf (q t : ℚ) (hq : 0 ≤ atCorner f t q) : 0 ≤ F q t := by
    dsimp [F, atCorner] at hq ⊢
    exact_mod_cast hq
  have edge (m b : ℝ)
      (h₀ : 0 ≤ F (m * (c.s₀ - c.s₀) + b) c.s₀)
      (h₁ : 0 ≤ F (m * (c.s₁ - c.s₀) + b) c.s₁) :
      0 ≤ F (m * (s - c.s₀) + b) s := by
    let C := (f.ca : ℝ) * m + f.cs
    let D := (f.ca : ℝ) * (b - m * c.s₀) + f.c₀
    have hF (t : ℝ) : F (m * (t - c.s₀) + b) t = C * t + D := by
      dsimp [F, C, D]
      ring
    rw [hF] at h₀ h₁ ⊢
    exact endpoints_le hs₀ hs₁ hlr h₀ h₁
  simp only [Form.val, packingPoint, mul_zero, add_zero]
  change 0 ≤ F a s
  by_cases hsign : 0 ≤ (f.ca : ℝ)
  · have he := edge m₀ c.lo₀ (by simpa only [sub_self, mul_zero, zero_add] using hf _ _ hll)
      (by change 0 ≤ F (L c.s₁) c.s₁; rw [hm₁]; exact hf _ _ hlr')
    exact he.trans (by dsimp [F]; linarith [mul_le_mul_of_nonneg_left ha₀ hsign])
  · have he := edge m₁ c.hi₀ (by simpa only [sub_self, mul_zero, zero_add] using hf _ _ hhl)
      (by change 0 ≤ F (H c.s₁) c.s₁; rw [hn₁]; exact hf _ _ hhr)
    exact he.trans (by dsimp [F]; linarith [mul_le_mul_of_nonpos_left ha₁ (le_of_not_ge hsign)])

/-- A single named cap for each branch and upper arm bounds the physical corner score. -/
theorem score_of_cornerCaps {c : Cell} {a s u b d f : ℝ}
    (hcert : c.checkCornerCaps = true) (hbox : c.Contains a s)
    (htrim : if c.zeroTrim then 3 * s - 1 - 3 * a ≤ 0 else 0 ≤ 3 * s - 1 - 3 * a)
    (hW : 0 ≤ s - 4 * a) (hW₈ : (s - 4 * a) / 8 ≤ u)
    (hu : (5 * s - 1) / 11 - a < u)
    (hb : Row24.OrdinaryUpperPackingBranch s a ((5 * s - 1) / 11) ((24 * s - 7) / 33) u b)
    (hd : UpperPackingDeficit s a u d)
    (hf : Row24.UpperPackingArm s a u ((24 * s - 7) / 33) ((5 * s - 1) / 11) f) :
    13 * u / 16 + 3 * (a + d) / 4 + 3 * f / 16 + packingTrimCost s a b ≤ (5 * s - 1) / 11 := by
  simp only [Cell.checkCornerCaps, Bool.and_eq_true] at hcert
  obtain ⟨⟨⟨hshape, _⟩, _⟩, hchecks⟩ := hcert
  have hshape' := hshape
  simp only [Cell.shapeOK, decide_eq_true_eq] at hshape'
  have hsr := hshape'.2.1
  obtain ⟨branch, hbranch, _, hbranchcaps⟩ := branch_form hb
  obtain ⟨entry, hentry, heval, hentrycaps⟩ := upper_form hf
  have hchecked := List.all_eq_true.mp (List.all_eq_true.mp hchecks branch hbranch) entry hentry
  obtain ⟨cap, hcap, hcapOK⟩ := List.any_eq_true.mp hchecked
  simp only [Cell.programCapOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hcapOK
  obtain ⟨⟨hcap0, hmono⟩, hchoice⟩ := hcapOK
  have hcapval (p : ℝ) : cap.val (packingPoint a s p) = cap.val (packingPoint a s 0) := by
    simp [Form.val, packingPoint, hcap0]
  have hv : u ≤ cap.val (packingPoint a s 0) := by
    rw [← hcapval u]
    rcases List.mem_append.mp hcap with h | h
    · exact hbranchcaps cap h
    · obtain ⟨row, hr, rfl⟩ := List.mem_map.mp h
      have := hentrycaps row hr
      simp only [Row24Signed.Form.val_add, Row24Signed.val_mass, packingPoint] at this ⊢
      linarith
  have hgoal : 0 ≤ (c.cornerGoal entry.1).val (packingPoint a s u) := by
    rcases hchoice with hbound | hempty
    · have he := corners_sound hbox hsr hbound
      let goal := c.cornerGoal entry.1
      have hcv : (atMass goal cap).val (packingPoint a s 0) =
          goal.val (packingPoint a s (cap.val (packingPoint a s 0))) := by
        simp only [atMass, Row24Signed.Form.val_add, Row24Signed.Form.val_sub,
          Row24Signed.Form.val_smul, Row24Signed.val_mass]
        simp [Form.val, packingPoint]
        ring
      rw [hcv] at he
      have hm : (goal.cp : ℝ) ≤ 0 := by exact_mod_cast hmono
      have hi := mul_le_mul_of_nonpos_left hv hm
      dsimp [Form.val, packingPoint] at hi he ⊢
      linarith
    · have he := corners_sound hbox hsr hempty
      have he' : 0 ≤ ((5 * s - 1) / 11 - a) - cap.val (packingPoint a s 0) := by
        simpa [floor, packingPoint] using he
      linarith
  have htrim' : c.trim.val (packingPoint a s u) = packingTrim s a := by
    cases hc : c.zeroTrim
    · simp only [hc, Bool.false_eq_true, ite_false] at htrim
      simp [Cell.trim, hc, trimRaw, packingPoint, packingTrim, max_eq_right htrim]
      ring
    · simp only [hc, ite_true] at htrim
      simp [Cell.trim, hc, packingTrim, max_eq_left htrim]
  have hspan : span.val (packingPoint a s u) = s - 4 * a := by simp [span, packingPoint]
  simp only [Cell.cornerGoal, packingGoal, Row24Signed.Form.val_sub, Row24Signed.Form.val_sum,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Row24Signed.Form.val_smul,
    Row24Signed.Form.val_add, Row24Signed.val_mass, Row24Signed.val_least, Row24Signed.val_ramp,
    hspan, htrim', heval] at hgoal
  dsimp [packingPoint] at hgoal
  norm_num at hgoal
  linarith [UpperPackingDeficit.le_ninth hd hW hW₈, Row24.packingTrimCost_le s a b]

end Erdos361.Certificates.Row24UpperPacking
