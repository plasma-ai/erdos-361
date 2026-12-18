module

public import Erdos361.UpperBound.Rows.Row20.Joint.Cover
public import Erdos361.UpperBound.Rows.Row20.Joint.PureRows
public import Erdos361.UpperBound.Rows.Row20.ShortFixed
public import Erdos361.UpperBound.Rows.Row2.Dual.Elementary
public import Erdos361.UpperBound.Rows.Row2.Dual.Sparse
public import Erdos361.UpperBound.Anchors.A15.Statement

import Erdos361.UpperBound.Rows.Row20.DensePhysical
import Erdos361.UpperBound.Anchors.A15.PureEightProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Packing, nesting, sparse-prefix and power rows of the order-eleven ramp -/

@[expose] public section

open Filter

namespace Erdos361.Row20.Joint

open Erdos361.Certificates

/-- A budgeted pair cap on multiples of `420` in the specified scale range. The window samples
run up to `t`, and the strict excess is tested at the geometric anchor. -/
def PairGateOn (lo hi t : ℝ) (h : ℕ) (rate : ℝ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
      lo ≤ a → a ≤ hi → benchmark < P anchor →
      ∀ u v : ℝ, 0 ≤ u → u ≤ t → 0 ≤ v → v ≤ t → (h : ℝ) * (u + v) ≤ 1 + a →
        windowMass P a u + windowMass P a v ≤ rate * a

/-- The restriction of the window-pair gate to the joint minimum scales. -/
abbrev PairGateAt (t : ℝ) (h : ℕ) (rate : ℝ) : Prop := PairGateOn middleStart highStart t h rate

/-- The tripled cap on multiples of 420 in both the short and joint scale ranges. -/
abbrev RampTripledGate : Prop := PairGateOn shortStart highStart right 3 (4 / 11)

/-- The tripled cap supplies the short reverse-window range. -/
theorem RampTripledGate.short (hgate : RampTripledGate) : ShortTripledGate := by
  intro U S P a hP hS hal har hex u v hu hut hv hvt hb
  have htop : middleStart ≤ highStart := by norm_num [middleStart, highStart]
  have h := hgate U S P a hP hS hal (har.trans htop) hex u v hu hut hv hvt (by simpa using hb)
  linarith

/-- The same cap supplies the joint minimum scales at either sampling cutoff. -/
theorem RampTripledGate.joint (hgate : RampTripledGate) : PairGateAt right 3 (4 / 11) := by
  intro U S P a hP hS hal har hex u v hu hut hv hvt hb
  have hstart : shortStart ≤ middleStart := by norm_num [shortStart, middleStart]
  exact hgate U S P a hP hS (hstart.trans hal) har hex u v hu hut hv hvt hb

/-- A paired cap on a larger sampling range also holds on the smaller range. -/
theorem PairGateAt.restrict {t₀ t₁ : ℝ} {h : ℕ} {rate : ℝ} (hgate : PairGateAt t₁ h rate)
    (ht : t₀ ≤ t₁) : PairGateAt t₀ h rate := by
  intro U S P a hP hS hal har hex u v hu hut hv hvt hb
  exact hgate U S P a hP hS hal har hex u v hu (hut.trans ht) hv (hvt.trans ht) hb

/-- The fixed-anchor doubled cap supplies the joint doubled gate for samples through the anchor. -/
theorem pairGateAt_anchor_of_doubled (hdouble : A15.DoubledGate) : PairGateAt anchor 2 (1 / 2) := by
  intro U S P a hP hS hal _ hex u v hu hut hv hvt hb
  have h := hdouble U S P a hP hS hex hal u v hu hut hv hvt (by simpa using hb)
  linarith

/-- A sparse suffix whose enlarged cutoff lies below the cell's lower ramp cutoff. -/
def jointSparseRowOK (c : Cell) (r : Row) : Bool :=
  Row2.Dual.sparseRowOKAt (sampling c) c r &&
    NQ.le (Row2.Dual.sparseCutoffAt (sampling c) c (r.pos.headD 0)) c.sLo

/-- Recognize the packing, nesting, sparse-prefix and power rows. -/
def standardRowOK (c : Cell) (r : Row) : Bool :=
  Row2.Dual.elementaryRowOKAt (sampling c) c r ||
    Row2.Dual.pairRowOK 2 (NQ.ofFrac 1 2) c r || Row2.Dual.pairRowOK 3 (NQ.ofFrac 4 11) c r ||
    jointSparseRowOK c r || pureEightRowOK c r

/-- The remaining donor rows after applying the ordinary window inequalities. -/
def ResidualProfileRowsOn (s : ℝ) (selected : List Cell) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ) (c : Cell),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
      middleStart ≤ a → a ≤ highStart → ramp s < P s → benchmark < P anchor →
      c ∈ selected → (c.sLo.val : ℝ) ≤ s → s ≤ (c.sHi.val : ℝ) →
      (c.aLo.val : ℝ) ≤ a → a ≤ c.aHi.val →
      ∀ r ∈ c.rows, standardRowOK c r = false →
        ∑ i ∈ Finset.range c.bins, coeff r i * windowMass P a (c.cutoff s - (i : ℝ) * a) ≤
          cost (c.position a) r

private def scaleRangeOK (c : Cell) : Bool :=
  NQ.le (NQ.ofFrac 27 1000) c.aLo && NQ.le c.aHi (NQ.ofFrac 1223 29260)

private theorem all_scaleRangeOK : cells.all scaleRangeOK = true := by decide +kernel

private theorem scale_in_range {c : Cell} (hc : c ∈ cells) {a : ℝ}
    (hal : (c.aLo.val : ℝ) ≤ a) (har : a ≤ c.aHi.val) : middleStart ≤ a ∧ a ≤ highStart := by
  have hc' := List.all_eq_true.mp all_scaleRangeOK c hc
  obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hc'
  refine ⟨?_, ?_⟩
  · simpa [middleStart, NQ.val_ofFrac] using (cast_le hl).trans hal
  · simpa [highStart, NQ.val_ofFrac] using har.trans (cast_le hr)

/-- The pair gates and the residual rows supply all profile rows on a selected joint subcover. -/
theorem profileRowsOn_of_gates {s : ℝ} (hs₀ : left ≤ s) (hs₁ : s ≤ right) {selected : List Cell}
    (hselected : ∀ c ∈ selected, c ∈ cells)
    (hdouble : PairGateAt (max anchor s) 2 (1 / 2))
    (htriple : PairGateAt (max anchor s) 3 (4 / 11))
    (hrest : ResidualProfileRowsOn s selected) : ProfileRowsOn s selected := by
  intro U S P a c hP hS hex hexA hc hsl hsr halc harc r hr
  obtain ⟨hal, har⟩ := scale_in_range (hselected c hc) halc harc
  have ha : 0 < a := (by norm_num [middleStart] : 0 < middleStart).trans_le hal
  have hcut₀ : 0 ≤ c.cutoff s := by
    cases hf : c.fixed
    · simpa [Cell.cutoff, hf] using (by norm_num [left] : 0 ≤ left).trans hs₀
    · norm_num [Cell.cutoff, hf, anchor]
  have hcutMax : c.cutoff s ≤ max anchor s := by
    cases hf : c.fixed <;> simp [Cell.cutoff, hf]
  have hcut₁ : c.cutoff s ≤ right :=
    hcutMax.trans (max_le (by norm_num [anchor, right]) hs₁)
  have hsample : c.cutoff s ≤ (sampling c).val := by
    rw [cast_sampling]
    cases hf : c.fixed <;> simp [Cell.cutoff, hf, hsr, anchor]
  by_cases he : Row2.Dual.elementaryRowOKAt (sampling c) c r = true
  · exact Row2.Dual.elementaryRow_sound_at hP ha hsample halc harc he
  by_cases h₂ : Row2.Dual.pairRowOK 2 (NQ.ofFrac 1 2) c r = true
  · have hbudget : ((2 : ℕ) : ℝ) * c.cutoff s ≤ 1 := by norm_num [right] at hcut₁ ⊢; linarith
    refine Row2.Dual.pairRow_sound hP ha (by decide) hcut₀ hbudget (NQ.ofFrac 1 2) ?_ hsample halc harc h₂
    intro u v hu hut hv hvt hb
    simpa [NQ.val_ofFrac] using
      hdouble U S P a hP hS hal har hexA u v hu (hut.trans hcutMax) hv (hvt.trans hcutMax) hb
  by_cases h₃ : Row2.Dual.pairRowOK 3 (NQ.ofFrac 4 11) c r = true
  · have hbudget : ((3 : ℕ) : ℝ) * c.cutoff s ≤ 1 := by norm_num [right] at hcut₁ ⊢; linarith
    refine Row2.Dual.pairRow_sound hP ha (by decide) hcut₀ hbudget (NQ.ofFrac 4 11) ?_ hsample halc harc h₃
    intro u v hu hut hv hvt hb
    simpa [NQ.val_ofFrac] using
      htriple U S P a hP hS hal har hexA u v hu (hut.trans hcutMax) hv (hvt.trans hcutMax) hb
  by_cases hsp : jointSparseRowOK c r = true
  · obtain ⟨hsparse, hsuffix⟩ := Bool.and_eq_true_iff.mp hsp
    have hsOne : s ≤ 1 := hs₁.trans (by norm_num [right])
    have hcap (u : ℝ) (hu : 1 / 30 ≤ u) (hut : u ≤ s) : P u ≤ Row2.sparseEnvelope u :=
      Row20.sparsePrefix s hs₀ hs₁ U S P a hP hS hex u hu hut
    exact Row2.Dual.sparseRow_sound_at hP hsample hsOne hcap halc harc
      ((cast_le hsuffix).trans hsl) hsparse
  by_cases h₈ : pureEightRowOK c r = true
  · have hcap (t : ℝ) (ht : 0 ≤ t) (hb : 8 * t ≤ 1 + a) :
        windowMass P a t ≤ 31 / 200 * a :=
      A15.all420_pureEight hP hS hal har hexA ht hb
    exact pureEightRow_sound hP ha.le hcap hsample halc harc h₈
  exact hrest U S P a c hP hS hal har hex hexA hc hsl hsr halc harc r hr (by
    simp [standardRowOK, Bool.eq_false_iff.mpr he, Bool.eq_false_iff.mpr h₂, Bool.eq_false_iff.mpr h₃,
      Bool.eq_false_iff.mpr hsp, Bool.eq_false_iff.mpr h₈])

end Erdos361.Row20.Joint
