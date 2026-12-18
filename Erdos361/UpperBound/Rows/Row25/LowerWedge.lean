module

public import Erdos361.UpperBound.Rows.Row25.Assembly
public import Erdos361.Certificates.Row3Gap.Checker
public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.Anchors.LiteralConductor
import Erdos361.Certificates.Dual
import Erdos361.UpperBound.Anchors.LiteralConductorChecked
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row19.Strips
public import Erdos361.UpperBound.Rows.Row25.G22Guards
import Erdos361.UpperBound.Rows.Row25.Top
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 25: the lower-wedge certificate rows

The moving cells use five through nine least-period windows. The nine-window seam may move the
cutoff down to `9a`, keep the same top cap and charge the discarded width.
-/

@[expose] public section

open Filter

namespace Erdos361.Row25

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The scale cut at `1/40` and the ratio cut give the outer bounds of the ledger. -/
theorem lowerWedge_geometry (_hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (ha : 1 / 40 ≤ a) (ha' : a ≤ 1593 / 8000 * s) :
    (5 : ℝ) / 47 * s ≤ a ∧ 3 / 125 ≤ a ∧ a ≤ 6 / 125 := by
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Bound an affine function by its values at the endpoints of an interval. -/
private theorem affine_le_of_endpoints {x l r c p C : ℝ} (hl : l ≤ x) (hr : x ≤ r)
    (hleft : c + p * l ≤ C) (hright : c + p * r ≤ C) : c + p * x ≤ C := by
  rcases le_total 0 p with hp | hp
  · linarith only [mul_le_mul_of_nonneg_left hr hp, hright]
  · linarith only [mul_le_mul_of_nonpos_left hl hp, hleft]

/-- Every affine gate in the physical coordinates is controlled by its four
corners in the ratio coordinates. -/
theorem lowerWedge_affine_le_corners {s a sl sh zl zh c p q C : ℝ}
    (hs : sl ≤ s) (hs' : s ≤ sh) (ha : zl * s ≤ a) (ha' : a ≤ zh * s)
    (hll : c + p * sl + q * (zl * sl) ≤ C) (hlr : c + p * sl + q * (zh * sl) ≤ C)
    (hrl : c + p * sh + q * (zl * sh) ≤ C) (hrr : c + p * sh + q * (zh * sh) ≤ C) :
    c + p * s + q * a ≤ C := by
  have hside (z : ℝ) (hl : c + p * sl + q * (z * sl) ≤ C)
      (hr : c + p * sh + q * (z * sh) ≤ C) : c + p * s + q * (z * s) ≤ C := by
    have h := affine_le_of_endpoints (c := c) (p := p + q * z) (C := C) hs hs'
      (by nlinarith only [hl]) (by nlinarith only [hr])
    nlinarith only [h]
  exact affine_le_of_endpoints ha ha' (hside zl hll hrl) (hside zh hlr hrr)

/-- The existing literal conductor covers all five exceptional orders of the lower
wedge, including the shorter ceiling at order 24. -/
theorem lowerWedge_le_of_literalTail (hP : StandingProfile U S P a)
    (h4620 : ∀ᶠ n in U, 4620 ∣ n) (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    {e : ℕ} (he : e ∈ ({16, 18, 24, 25, 27} : Finset ℕ)) {C : ℝ}
    (hC : C ≤ Anchors.literalCeiling e) (htail : LabelTail U S e 0 C) :
    P s ≤ bound s := by
  have h420 : ∀ᶠ n in U, 420 ∣ n := h4620.mono fun _ hn => (by decide : 420 ∣ 4620).trans hn
  refine (Anchors.literalConductor_le_max hP h420 he (Row19.labelTail_mono htail hC)).trans ?_
  unfold bound
  exact max_le (by linarith) (by linarith)

/-- Under lower-wedge excess the existing G22 and A12 ceilings rule out
their zero-label tails. -/
theorem lowerWedge_noTail (hP : StandingProfile U S P a)
    (h4620 : ∀ᶠ n in U, 4620 ∣ n) (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (ha : 1 / 40 ≤ a) (hex : bound s < P s) {e : ℕ} {C : ℝ}
    (hC : G22Guarded e C ∨
      (e ∈ ({16, 18, 24, 25, 27} : Finset ℕ) ∧ C ≤ Anchors.literalCeiling e)) :
    ¬ LabelTail U S e 0 C := by
  intro htail
  rcases hC with hG | ⟨he, hc⟩
  · exact hex.not_ge (profile_le_bound_of_g22Tail_least hP h4620 (by linarith) hs hs' hG htail)
  · exact hex.not_ge (lowerWedge_le_of_literalTail hP h4620 hs hs' he hc htail)

/-- The ledger always uses the original `s` for the excess and top cap. The cutoff
`t` of the windows may move down, with at most `s - t` prefix mass lost. -/
theorem lowerWedge_physical (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) (ha : 1 / 40 ≤ a) (ha' : a ≤ 1593 / 8000 * s)
    (hex : bound s < P s) {t : ℝ} (ht : t ≤ s) (K : ℕ)
    (hbottom : t - (K : ℝ) * a ≤ a) :
    let m := fun i : ℕ => windowMass P a (t - (i : ℝ) * a)
    P s ≤ (∑ i ∈ Finset.range K, m i) + (s - t) ∧ m 0 ≤ a / 4 ∧
      (∀ i : ℕ, m (i + 1) ≤ m i) ∧
      (∀ i : ℕ, 0 ≤ m i) ∧
      ∀ i : ℕ, m i ≤ min a (max 0 (t - (i : ℝ) * a - a)) := by
  dsimp only
  have ha₀ : 0 < a := by linarith
  have hwin := windowMassBounds U S P _ a hP.toIsProfile (leastPositive_actualPeriod hP ha₀)
  have htop := windowMass_le_quarter hP h4620 hs hs' ha (by linarith) hex
  have hsum := windowTelescoping hP t K hbottom
  refine ⟨by linarith [profile_sub_le hP.toIsProfile ht], ?_, ?_, ?_, ?_⟩
  · simpa using (hwin.1 ht).trans htop
  · intro i
    apply hwin.1
    push_cast
    linarith
  · intro i
    exact (hwin.2.2 _).1
  · intro i
    refine le_min (hwin.2.2 _).2 ?_
    let u := t - (i : ℝ) * a
    change windowMass P a u ≤ max 0 (u - a)
    have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
    rcases le_or_gt u a with hu | hu
    · unfold windowMass
      rw [hzero u hu, hzero (u - a) (by linarith), sub_zero]
      exact le_max_left _ _
    · have hsite := profile_sub_le hP.toIsProfile hu.le
      have hnonneg := profile_nonneg hP.toIsProfile (u - a)
      unfold windowMass
      linarith [hzero a le_rfl, le_max_right 0 (u - a)]

/-- The nine-window seam uses eight windows at `9a`, charging the site cost
back to `s`. -/
theorem lowerWedge_seam (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) (ha : 1 / 40 ≤ a) (ha' : a ≤ 1593 / 8000 * s)
    (hex : bound s < P s) (hseam : 9 * a ≤ s) :
    let m := fun i : ℕ => windowMass P a (9 * a - (i : ℝ) * a)
    P s ≤ (∑ i ∈ Finset.range 8, m i) + (s - 9 * a) ∧ m 0 ≤ a / 4 ∧
      (∀ i : ℕ, m (i + 1) ≤ m i) ∧
      (∀ i : ℕ, 0 ≤ m i) ∧
      ∀ i : ℕ, m i ≤ min a (max 0 (9 * a - (i : ℝ) * a - a)) :=
  lowerWedge_physical hP h4620 hs hs' ha ha' hex hseam 8 (by norm_num; linarith)

/-- Apply a cell's dual at its left cutoff. The objective includes the seam site
charge, which is zero when the windows end at the original cutoff. -/
theorem lowerWedge_le_of_dual {ι : Type*} {K : ℕ} {s₀ fee : ℝ}
    (rows : List ι) (weight : ι → ℝ) (coeff : ι → ℕ → ℝ) (cap : ι → ℝ) (m : ℕ → ℝ)
    (hs : s₀ ≤ s) (hprefix : P s ≤ (∑ i ∈ Finset.range K, m i) + fee)
    (hm : ∀ i, 0 ≤ m i) (hw : ∀ r ∈ rows, 0 ≤ weight r)
    (hrow : ∀ r ∈ rows, ∑ i ∈ Finset.range K, coeff r i * m i ≤ cap r)
    (hload : ∀ i < K, 1 ≤ (rows.map fun r => weight r * coeff r i).sum)
    (hcost : (rows.map fun r => weight r * cap r).sum + fee ≤ bound s₀) :
    P s ≤ bound s := by
  have h := Certificates.sum_le_of_dual rows K weight coeff cap m hm hw hrow hload
  unfold bound at hcost ⊢
  linarith

/-- A ratio rectangle and its prefix objective. The rectangle retains the
original cutoff even when the objective uses the seam cutoff. -/
structure LowerWedgeCell where
  slo : ℚ
  shi : ℚ
  zlo : ℚ
  zhi : ℚ
  windows : ℕ
  seam : Bool
  fee : ℚ

/-- The site charge and window count are valid on the entire cell. -/
def lowerWedgeGeometryOK (L : LowerWedgeCell) : Bool :=
  if L.seam then
    decide (L.windows = 8 ∧ 9 * L.zhi ≤ 1 ∧ L.shi * (1 - 9 * L.zlo) ≤ L.fee)
  else
    decide (1 ≤ ((L.windows : ℚ) + 1) * L.zlo ∧ 0 ≤ L.fee)

/-- The cutoff at which this cell counts its windows. -/
noncomputable def LowerWedgeCell.cutoff (L : LowerWedgeCell) (s a : ℝ) : ℝ :=
  if L.seam then 9 * a else s

/-- The geometry of a checked cell gives its objective and physical window rows. -/
theorem lowerWedge_cell_physical {L : LowerWedgeCell} (hcheck : lowerWedgeGeometryOK L = true)
    (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) (ha : 1 / 40 ≤ a) (ha' : a ≤ 1593 / 8000 * s)
    (hsh : s ≤ (L.shi : ℝ)) (hz₀ : (L.zlo : ℝ) * s ≤ a) (hz₁ : a ≤ (L.zhi : ℝ) * s)
    (hex : bound s < P s) :
    let m := fun i : ℕ => windowMass P a (L.cutoff s a - (i : ℝ) * a)
    P s ≤ (∑ i ∈ Finset.range L.windows, m i) + (L.fee : ℝ) ∧ (∀ i, 0 ≤ m i) := by
  have hspos : 0 ≤ s := by linarith
  have hcut : L.cutoff s a ≤ s := by
    by_cases h : L.seam = true
    · simp only [lowerWedgeGeometryOK, h, ite_true, decide_eq_true_eq] at hcheck
      simp only [LowerWedgeCell.cutoff, h, ite_true]
      have hcap : 9 * (L.zhi : ℝ) ≤ 1 := by exact_mod_cast hcheck.2.1
      nlinarith only [hz₁, mul_le_mul_of_nonneg_right hcap hspos]
    · simp [LowerWedgeCell.cutoff, h]
  have hfee : s - L.cutoff s a ≤ (L.fee : ℝ) := by
    by_cases h : L.seam = true
    · simp only [lowerWedgeGeometryOK, h, ite_true, decide_eq_true_eq] at hcheck
      simp only [LowerWedgeCell.cutoff, h, ite_true] at hcut ⊢
      have hC : (L.shi : ℝ) * (1 - 9 * (L.zlo : ℝ)) ≤ (L.fee : ℝ) := by
        exact_mod_cast hcheck.2.2
      have hr : 0 ≤ 1 - 9 * (L.zlo : ℝ) := by
        have hspos' : 0 < s := by linarith
        by_contra! hneg
        have hb := mul_neg_of_neg_of_pos hneg hspos'
        nlinarith only [hcut, hz₀, hb]
      nlinarith only [hC, hz₀, mul_le_mul_of_nonneg_right hsh hr]
    · rw [lowerWedgeGeometryOK, ite_eq_right h, decide_eq_true_eq] at hcheck
      rw [LowerWedgeCell.cutoff, ite_eq_right h, sub_self]
      exact_mod_cast hcheck.2
  have hb : L.cutoff s a - (L.windows : ℝ) * a ≤ a := by
    by_cases h : L.seam = true
    · simp only [lowerWedgeGeometryOK, h, ite_true, decide_eq_true_eq] at hcheck
      simp only [LowerWedgeCell.cutoff, h, ite_true, hcheck.1, Nat.cast_ofNat]
      linarith
    · rw [lowerWedgeGeometryOK, ite_eq_right h, decide_eq_true_eq] at hcheck
      rw [LowerWedgeCell.cutoff, ite_eq_right h]
      have hK : 1 ≤ ((L.windows : ℝ) + 1) * (L.zlo : ℝ) := by exact_mod_cast hcheck.1
      have hK₀ : 0 ≤ (L.windows : ℝ) + 1 := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left hz₀ hK₀, mul_le_mul_of_nonneg_right hK hspos]
  obtain ⟨hprefix, -, -, hm, -⟩ :=
    lowerWedge_physical hP h4620 hs hs' ha ha' hex hcut L.windows hb
  exact ⟨hprefix.trans (add_le_add le_rfl hfee), hm⟩

/-- The rational checks on a lower-wedge cell's selected rows. -/
def lowerWedgeDualOK (L : LowerWedgeCell) (rows : List Certificates.Row3Gap.Row) : Bool :=
  (rows.all (fun r => decide (0 < r.weight) && r.terms.all (fun t => Nat.blt t.1 L.windows)) &&
    (List.range L.windows).all (fun i => decide (1 ≤ Certificates.Row3Gap.load rows i))) &&
    decide ((rows.map fun r => r.weight * r.cap).sum + L.fee ≤ 3 / 13 * L.slo - 1 / 52)

/-- Interpret the rational load and cost checks at the real window masses. -/
theorem lowerWedge_le_of_checked_dual {L : LowerWedgeCell} {rows : List Certificates.Row3Gap.Row}
    (hcheck : lowerWedgeDualOK L rows = true) (m : ℕ → ℝ)
    (hs : (L.slo : ℝ) ≤ s)
    (hprefix : P s ≤ (∑ i ∈ Finset.range L.windows, m i) + (L.fee : ℝ))
    (hm : ∀ i, 0 ≤ m i)
    (hrow : ∀ r ∈ rows, ∑ i ∈ Finset.range L.windows,
      (Certificates.Row3Gap.coeff r i : ℝ) * m i ≤ (r.cap : ℝ)) :
    P s ≤ bound s := by
  simp only [lowerWedgeDualOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hweight, hload⟩, hcost⟩ := hcheck
  refine lowerWedge_le_of_dual rows (fun r => (r.weight : ℝ))
    (fun r i => (Certificates.Row3Gap.coeff r i : ℝ)) (fun r => (r.cap : ℝ))
    m hs hprefix hm ?_ hrow ?_ ?_
  · intro r hr
    have hw : (0 : ℚ) < r.weight := (hweight r hr).1
    exact_mod_cast hw.le
  · intro i hi
    have h : (1 : ℚ) ≤ Certificates.Row3Gap.load rows i := hload i (List.mem_range.mpr hi)
    have hc : (1 : ℝ) ≤ (Certificates.Row3Gap.load rows i : ℝ) := by exact_mod_cast h
    simpa only [Certificates.Row3Gap.load, Rat.cast_list_sum, List.map_map, Function.comp_def,
      Rat.cast_mul, Rat.cast_intCast] using hc
  · have hc := (Rat.cast_le (K := ℝ)).mpr hcost
    simpa [bound, Rat.cast_list_sum, List.map_map, Function.comp_def] using hc

end Erdos361.Row25
