module

public import Erdos361.UpperBound.Rows.Row20.Small
import Erdos361.UpperBound.Rows.Row20.Joint.Doubled
import Erdos361.UpperBound.Rows.Row20.Joint.DonorRows
import Erdos361.UpperBound.Rows.Row20.ShortTripledDeep
import Erdos361.UpperBound.Anchors.A15.DoubledGate
import Erdos361.UpperBound.Anchors.A15.PureEightProfile
import Erdos361.UpperBound.General.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Strictness of the joint Row 20 bound inside the ramp

Choose a cell covering both the actual cutoff and a smaller cutoff.
The moving budget is bounded by the ramp at the smaller cutoff.
The fixed budget contradicts the excess at the anchor.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row20 Row20.Joint Certificates

/-- A cutoff just below `s` can be chosen so that every cell reaching
that cutoff from below also reaches `s`. -/
private theorem joint_from_left {s : ℝ} (hl : left < s) (cs : List Cell) :
    ∃ u, left ≤ u ∧ u < s ∧ ∀ c ∈ cs, u ≤ (c.sHi.val : ℝ) → s ≤ (c.sHi.val : ℝ) := by
  induction cs with
  | nil => exact ⟨left, le_rfl, hl, by simp⟩
  | cons c cs ih =>
    obtain ⟨u, hsl, hsr, h⟩ := ih
    rcases le_or_gt s (c.sHi.val : ℝ) with hc | hc
    · refine ⟨u, hsl, hsr, ?_⟩
      intro d hd hsd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hc
      · exact h d hd hsd
    obtain ⟨t, ht, htr⟩ := exists_between (max_lt hsr hc)
    obtain ⟨hst, hct⟩ := max_lt_iff.mp ht
    refine ⟨t, hsl.trans hst.le, htr, ?_⟩
    intro d hd htd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact (hct.not_ge htd).elim
    · exact h d hd (hst.le.trans htd)

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The sparse estimate supplies the only row that would otherwise
need a strict excess at the moving cutoff. -/
private theorem joint_ramp_rows (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 83 / 280 < s) (hu : s < 3 / 10) (hex : benchmark < P anchor)
    (hsparse : ∀ t, 1 / 30 ≤ t → t ≤ s → P t ≤ sparseScore t)
    (hal : middleStart ≤ a) (har : a ≤ highStart) {c : Cell}
    (hc : c ∈ cells) (hsl : (c.sLo.val : ℝ) ≤ s)
    (halc : (c.aLo.val : ℝ) ≤ a) (harc : a ≤ (c.aHi.val : ℝ))
    (hsample : c.cutoff s ≤ ((sampling c).val : ℝ)) :
    RowsHold c (c.position a) (fun i => windowMass P a (c.cutoff s - (i : ℝ) * a)) := by
  have ha : 0 < a := (by norm_num [middleStart] : 0 < middleStart).trans_le hal
  have hcut₀ : 0 ≤ c.cutoff s := by
    cases hf : c.fixed <;> norm_num [Cell.cutoff, hf, anchor]
    linarith only [hl]
  have hcut₁ : c.cutoff s ≤ right := by
    cases hf : c.fixed <;> norm_num [Cell.cutoff, hf, anchor, right]
    exact hu.le
  intro r hr
  by_cases he : Row2.Dual.elementaryRowOKAt (sampling c) c r = true
  · exact Row2.Dual.elementaryRow_sound_at hP ha hsample halc harc he
  by_cases h₂ : Row2.Dual.pairRowOK 2 (NQ.ofFrac 1 2) c r = true
  · have hbudget : ((2 : ℕ) : ℝ) * c.cutoff s ≤ 1 := by
      norm_num [right] at hcut₁ ⊢
      linarith only [hcut₁]
    refine Row2.Dual.pairRow_sound hP ha (by decide) hcut₀ hbudget (NQ.ofFrac 1 2) ?_ hsample halc harc h₂
    intro u v hu hut hv hvt hb
    simpa [NQ.val_ofFrac] using
      pairGateAt_of_smallDoubledTailCap A15.smallDoubledTailCap right U S P a hP hS hal har
        hex u v hu (hut.trans hcut₁) hv (hvt.trans hcut₁) hb
  by_cases h₃ : Row2.Dual.pairRowOK 3 (NQ.ofFrac 4 11) c r = true
  · have hbudget : ((3 : ℕ) : ℝ) * c.cutoff s ≤ 1 := by
      norm_num [right] at hcut₁ ⊢
      linarith only [hcut₁]
    refine Row2.Dual.pairRow_sound hP ha (by decide) hcut₀ hbudget (NQ.ofFrac 4 11) ?_ hsample halc harc h₃
    intro u v hu hut hv hvt hb
    simpa [NQ.val_ofFrac] using
      rampTripledGate.joint U S P a hP hS hal har hex
        u v hu (hut.trans hcut₁) hv (hvt.trans hcut₁) hb
  by_cases hsp : jointSparseRowOK c r = true
  · obtain ⟨hcap, hsuffix⟩ := Bool.and_eq_true_iff.mp hsp
    exact Row2.Dual.sparseRow_sound_at hP hsample (by linarith only [hu] : s ≤ 1)
      hsparse halc harc ((cast_le hsuffix).trans hsl) hcap
  by_cases h₈ : pureEightRowOK c r = true
  · have hcap (t : ℝ) (ht : 0 ≤ t) (hb : 8 * t ≤ 1 + a) :
        windowMass P a t ≤ 31 / 200 * a :=
      A15.all420_pureEight hP hS hal har hex ht hb
    exact pureEightRow_sound hP ha.le hcap hsample halc harc h₈
  have hd := List.all_eq_true.mp (List.all_eq_true.mp standard_or_donor c hc) r hr
  simp [standardRowOK, Bool.eq_false_iff.mpr he, Bool.eq_false_iff.mpr h₂,
    Bool.eq_false_iff.mpr h₃, Bool.eq_false_iff.mpr hsp, Bool.eq_false_iff.mpr h₈] at hd
  exact donorRow_sound hP hS hsample halc harc (donorRow_checked hc hr hd)

/-- Equality inside the ramp forces the anchor bound throughout
the joint range of minimum scales when the sparse estimate holds. -/
theorem eleven_side_left_joint (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 83 / 280 < s) (hu : s < 3 / 10) (hm : P s = (3 * s - 3 / 10) / 11)
    (hex : benchmark < P anchor)
    (hsparse : ∀ t, 1 / 30 ≤ t → t ≤ s → P t ≤ sparseScore t)
    (hal : middleStart ≤ a) (har : a ≤ highStart) : False := by
  obtain ⟨u, hsl, hsr, hend⟩ := joint_from_left (s := s) hl cells
  obtain ⟨c, hc, hcl, hcr, halc, harc⟩ := rectangle_cover hsl (hsr.le.trans hu.le) hal har
  have hr := hend c hc hcr
  have hcheck := List.all_eq_true.mp cells_ok c hc
  have hpos := Cell.position_mem halc harc
  have hcutoff : c.cutoff s ≤ ((sampling c).val : ℝ) := by
    rw [cast_sampling]
    cases h : c.fixed <;> simp [Cell.cutoff, h, hr, anchor]
  have hbottom : c.cutoff s - (c.bins : ℝ) * a ≤ a := by
    have hsample := hcutoff.trans (sampled_le_bins hcheck)
    have hscale := mul_le_mul_of_nonneg_left halc (show (0 : ℝ) ≤ (c.bins + 1 : ℕ) by positivity)
    push_cast at hsample hscale
    linarith only [hsample, hscale]
  have ha : 0 ≤ a := (by norm_num [middleStart] : 0 ≤ middleStart).trans hal
  have hrows := joint_ramp_rows hP hS hl hu hex hsparse hal har hc
    (hcl.trans hsr.le) halc harc hcutoff
  have hmass := cell_sound hcheck hpos.1 hpos.2 (m := fun i =>
    windowMass P a (c.cutoff s - (i : ℝ) * a))
    (fun _ => sub_nonneg.mpr (Shared.profile_monotone hP.toIsProfile (sub_le_self _ ha))) hrows
  rw [← windowTelescoping hP (c.cutoff s) c.bins hbottom] at hmass
  cases h : c.fixed
  · simp only [Cell.cutoff, h, Bool.false_eq_true, ite_false] at hmass
    have hle := hmass.trans (moving_budget_le h hsl hcl)
    unfold ramp at hle
    linarith only [hm, hle, hsr]
  · simp only [Cell.cutoff, h, ite_true, fixed_budget h] at hmass
    exact hex.not_ge hmass

end Erdos361.Reciprocal
