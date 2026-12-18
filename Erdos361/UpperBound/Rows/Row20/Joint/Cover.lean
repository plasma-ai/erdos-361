module

public import Erdos361.Certificates.Row20Joint.Sound
public import Erdos361.Certificates.Row20Joint.Data
public import Erdos361.UpperBound.Rows.Row20.Basic

import Erdos361.UpperBound.General.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Fixed and moving joint certificates for the middle minimum scales -/

@[expose] public section

open Filter

namespace Erdos361.Row20.Joint

open Erdos361.Certificates

/-- Each cutoff and minimum scale in the joint range lies in one of its checked cells. -/
theorem rectangle_cover {s a : ℝ} (hs₀ : left ≤ s) (hs₁ : s ≤ right)
    (ha₀ : middleStart ≤ a) (ha₁ : a ≤ highStart) :
    ∃ c ∈ cells, (c.sLo.val : ℝ) ≤ s ∧ s ≤ c.sHi.val ∧
      (c.aLo.val : ℝ) ≤ a ∧ a ≤ c.aHi.val := by
  obtain ⟨slab, hslab, hslo, hshi⟩ := cutoffCover_sound hs₁ slabs ⟨83, 279⟩
    (by simpa [NQ.val, NQ.den, left] using hs₀) (by norm_num [NQ.val, NQ.den]) slabs_cover
  have hcheck := List.all_eq_true.mp slabs_ok slab hslab
  have hlow : ((NQ.ofFrac 27 1000).val : ℝ) ≤ a := by simpa [NQ.val_ofFrac, middleStart] using ha₀
  have hhigh : a ≤ ((NQ.ofFrac 1223 29260).val : ℝ) := by simpa [NQ.val_ofFrac, highStart] using ha₁
  obtain ⟨c, hc, hbound⟩ := scaleCover_sound hslo hshi hhigh (slab.select cells)
    (NQ.ofFrac 27 1000) hlow (by norm_num [NQ.val_ofFrac]) hcheck
  exact ⟨c, Slab.mem_of_select hc, hbound⟩

/-- The physical cutoff is the anchor for a fixed cell, or the given cutoff for a moving cell. -/
noncomputable def Cell.cutoff (c : Cell) (s : ℝ) : ℝ := if c.fixed then anchor else s

/-- The relative minimum-scale coordinate of a point in the cell. -/
noncomputable def Cell.position (c : Cell) (a : ℝ) : ℝ :=
  (a - c.aLo.val) / ((c.aHi.val : ℝ) - c.aLo.val)

/-- The relative coordinate is in the unit interval throughout the cell. -/
theorem Cell.position_mem {c : Cell} {a : ℝ} (hlo : (c.aLo.val : ℝ) ≤ a)
    (hhi : a ≤ (c.aHi.val : ℝ)) : 0 ≤ c.position a ∧ c.position a ≤ 1 := by
  unfold Cell.position
  have hspan := sub_nonneg.mpr (hlo.trans hhi)
  refine ⟨div_nonneg (sub_nonneg.mpr hlo) hspan, ?_⟩
  by_cases hz : (c.aHi.val : ℝ) - c.aLo.val = 0
  · simp [hz]
  · refine (div_le_iff₀ (lt_of_le_of_ne hspan (Ne.symm hz))).mpr ?_
    linarith

/-- The sampled window rows used in the joint range. The exact row coefficients
and both endpoint costs are the data of `cells`; the input asserts the physical inequality
for each row at the corresponding affine interpolant. -/
def ProfileRowsOn (s : ℝ) (selected : List Cell) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ) (c : Cell),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
      ramp s < P s → benchmark < P anchor →
      c ∈ selected → (c.sLo.val : ℝ) ≤ s → s ≤ (c.sHi.val : ℝ) →
      (c.aLo.val : ℝ) ≤ a → a ≤ (c.aHi.val : ℝ) →
      RowsHold c (c.position a) (fun i => windowMass P a (c.cutoff s - (i : ℝ) * a))

/-- The physical rows for the full joint certificate throughout the ramp. -/
def ProfileRows : Prop := ∀ s, left ≤ s → s ≤ right → ProfileRowsOn s cells

/-- The certificate budget on a fixed cell agrees with the benchmark at the join. -/
theorem fixed_budget {c : Cell} (h : c.fixed = true) : ((budget c).val : ℝ) = benchmark := by
  norm_num [budget, h, benchmark, NQ.val_ofFrac]

/-- The moving budget is at most the ramp at any eligible cutoff. -/
theorem moving_budget_le {c : Cell} (h : c.fixed = false) {s : ℝ}
    (hsl : left ≤ s) (hs : (c.sLo.val : ℝ) ≤ s) : ((budget c).val : ℝ) ≤ ramp s := by
  simp only [budget, h, Bool.cond_false, NQ.val_divNat, NQ.val_tsub, NQ.val_nsmul,
    Rat.cast_div, Rat.cast_max, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zero]
  norm_num [NQ.val_ofFrac, ramp]
  rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 11), max_le_iff]
  norm_num [left] at hsl
  constructor <;> linarith

/-- Any checked subcover at the given cutoff suffices for the middle scale range. -/
theorem scaled_middle_of_cover {s : ℝ} (hs₀ : left ≤ s) (hs₁ : s ≤ right) {selected : List Cell}
    (hselected : ∀ c ∈ selected, c ∈ cells)
    (hcover : ∀ a, middleStart ≤ a → a ≤ highStart →
      ∃ c ∈ selected, (c.sLo.val : ℝ) ≤ s ∧ s ≤ c.sHi.val ∧
        (c.aLo.val : ℝ) ≤ a ∧ a ≤ c.aHi.val)
    (hrows : ProfileRowsOn s selected) :
    ScaledPrefixBound 420 s (ramp s) middleStart highStart := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS ha₀ hal har hex
  have hexA := anchor_excess_of_ramp_excess hP.toIsProfile hs₀ hs₁ hex
  obtain ⟨c, hc, hcl, hcr, halc, harc⟩ := hcover a hal har
  have hcheck := List.all_eq_true.mp cells_ok c (hselected c hc)
  have hpos := Cell.position_mem halc harc
  have hcutoff : c.cutoff s ≤ ((sampling c).val : ℝ) := by
    rw [cast_sampling]
    cases h : c.fixed <;> simp [Cell.cutoff, h, hcr, anchor]
  have hbottom : c.cutoff s - (c.bins : ℝ) * a ≤ a := by
    have hsample := hcutoff.trans (sampled_le_bins hcheck)
    have hscale := mul_le_mul_of_nonneg_left halc (show (0 : ℝ) ≤ (c.bins + 1 : ℕ) by positivity)
    push_cast at hsample hscale
    linarith
  have hmass := cell_sound hcheck hpos.1 hpos.2 (m := fun i =>
    windowMass P a (c.cutoff s - (i : ℝ) * a))
    (fun i => sub_nonneg.mpr (Shared.profile_monotone hP.toIsProfile (sub_le_self _ ha₀)))
    (hrows U S P a c hP hS hex hexA hc hcl hcr halc harc)
  rw [← windowTelescoping hP (c.cutoff s) c.bins hbottom] at hmass
  cases h : c.fixed
  · simp only [Cell.cutoff, h, Bool.false_eq_true, ite_false] at hmass
    exact hex.not_ge (hmass.trans (moving_budget_le h hs₀ hcl))
  · simp only [Cell.cutoff, h, ite_true, fixed_budget h] at hmass
    exact hexA.not_ge hmass

/-- The full rectangle union supplies the middle scale range at every ramp cutoff. -/
theorem scaled_middle (hrows : ProfileRows) {s : ℝ} (hs₀ : left ≤ s) (hs₁ : s ≤ right) :
    ScaledPrefixBound 420 s (ramp s) middleStart highStart :=
  scaled_middle_of_cover hs₀ hs₁ (fun _ hc => hc) (fun _ => rectangle_cover hs₀ hs₁) (hrows s hs₀ hs₁)

end Erdos361.Row20.Joint
