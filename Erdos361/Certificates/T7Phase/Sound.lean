module

public import Erdos361.Certificates.T7Phase.Phase
public import Erdos361.Certificates.T7Phase.Rows
public import Erdos361.Certificates.T7Windows.Sound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Soundness of the phase cells

`Cell.sound`: a cell checked against its checked group bounds `P(23/60)` by `1/12` at every
least scale `a` in the scale interval of the group, along targets divisible by `420` where the
period caps hold, when its rows hold for the profile (`Row.Holds`). The pair, growth and reflect
rows hold for every such profile (`Row.holds_pair`, `Row.holds_pairY`, `Row.holds_growth`,
`Row.holds_reflect`); the density, word, triple, donor and Lev rows are left to the anchor.

At `a` the gates of the rows hold, since they are affine and checked at both ends. Each row
bounds the bin masses its coefficients select by its cost at `a` (`Row.sound`). The costs are
convex in `a`, so the weighted rows give at most the interpolation of their knot values. The
residual weights give at most the interpolated strip sums (`Group.phase_le`). The bins telescope
to `P(23/60)`, and the bound at both knots of the subcell gives `1/12`. -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Certificates.T7Phase

open Erdos361 Erdos361.Shared Cert8A

/-! ## Gates and edges -/

/-- A test of `f ≤ f'` at both ends of the scale interval holds between them. -/
theorem Group.affLe_real {g : Group} {f f' : Aff} (h : g.affLe f f' = true) {a : ℝ}
    (hlo : (g.lo.val : ℝ) ≤ a) (hhi : a ≤ (g.hi.val : ℝ)) : f.real a ≤ f'.real a := by
  simp only [Group.affLe, Group.atEnds, Bool.and_eq_true, SQ.le_iff] at h
  have h₀ := (Rat.cast_le (K := ℝ)).mpr h.1
  have h₁ := (Rat.cast_le (K := ℝ)).mpr h.2
  rw [Aff.eval_val, Aff.eval_val] at h₀ h₁
  unfold Aff.real at h₀ h₁ ⊢
  rcases le_total (f.c₁.val : ℝ) f'.c₁.val with hc | hc
  · nlinarith
  · nlinarith

/-- Equal affine functions agree. -/
theorem affEq_real {f f' : Aff} (h : affEq f f' = true) (a : ℝ) : f.real a = f'.real a := by
  simp only [affEq, sqEq, Bool.and_eq_true, SQ.le_iff] at h
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h
  unfold Aff.real
  rw [le_antisymm h₁ h₂, le_antisymm h₃ h₄]

/-- At a scale of a checked group the edges decrease from the cutoff to the scale. -/
theorem Group.edges_real {g : Group} (hg : g.ok = true) {a : ℝ} (hlo : (g.lo.val : ℝ) ≤ a)
    (hhi : a ≤ (g.hi.val : ℝ)) :
    (g.edge 0).real a = cutoff.val ∧ (g.edge g.K).real a = a ∧
      ∀ i j, i ≤ j → j ≤ g.K → (g.edge j).real a ≤ (g.edge i).real a := by
  simp only [Group.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, h0⟩, hK⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hstep⟩, -⟩, -⟩, -⟩ := hg
  refine ⟨?_, ?_, fun i j hij hj => ?_⟩
  · rw [affEq_real h0, Aff.real_const, SQ.val_ofNQ]
  · rw [affEq_real hK, Aff.real_scale, SQ.val_ofNat]
    simp
  · induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
      exact (Group.affLe_real (hstep j (by omega)) hlo hhi).trans (ih (by omega))

/-- The bins of a checked window of the period `k a` carry the window mass at its top. -/
theorem Group.sum_window {g : Group} {P : ℝ → ℝ} {a : ℝ} (hzero : ∀ z ≤ a, P z = 0)
    (hlo : (g.lo.val : ℝ) ≤ a) (hhi : a ≤ (g.hi.val : ℝ)) (hEK : (g.edge g.K).real a = a)
    {k : ℕ} {w : ℕ × ℕ} (hw : g.windowOK k w = true) :
    ∑ r ∈ Finset.range g.K, (ind w.1 w.2 r : ℝ) *
      (P ((g.edge r).real a) - P ((g.edge (r + 1)).real a)) =
      windowMass P (k * a) ((g.edge w.1).real a) := by
  simp only [Group.windowOK, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq,
    Nat.beq_eq] at hw
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hw
  rw [sum_ind_mul (fun r => P ((g.edge r).real a)) h₁.le, min_eq_left (by omega),
    min_eq_left h₂, windowMass]
  rcases h₃ with h | ⟨hK, h⟩
  · rw [affEq_real h a]
    simp [SQ.val_ofNat]
  · have h' := Group.affLe_real h hlo hhi
    simp only [Aff.real_sub, Aff.real_scale, SQ.val_ofNat, Rat.cast_natCast, Nat.cast_one,
      Rat.cast_one, one_mul] at h'
    rw [hK, hEK, hzero a le_rfl, hzero _ h']

/-- The coefficient sum of a list of windows. -/
theorem sum_slots (f : ℕ → ℝ) (K : ℕ) (slots : List (ℕ × ℕ)) :
    ∑ r ∈ Finset.range K, ((slots.foldr (fun w t => ind w.1 w.2 r + t) 0 : ℕ) : ℝ) *
      (f r - f (r + 1)) = (slots.map fun w =>
        ∑ r ∈ Finset.range K, (ind w.1 w.2 r : ℝ) * (f r - f (r + 1))).sum := by
  induction slots with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, Nat.cast_add, add_mul,
      Finset.sum_add_distrib, ih]

/-- The sum of the tops of a word. -/
theorem Group.topSum_real (g : Group) (slots : List (ℕ × ℕ)) (a : ℝ) :
    (g.topSum slots).real a = (slots.map fun w => (g.edge w.1).real a).sum := by
  induction slots with
  | nil => simp [Group.topSum, SQ.val_ofNat]
  | cons w ws ih =>
    simp only [Group.topSum, List.foldr_cons, Aff.real_add, List.map_cons,
      List.sum_cons] at ih ⊢
    rw [ih]

/-- The windows counted dense at both ends are dense between them. -/
theorem Group.denseCount_le {g : Group} {Dc : Aff} {a : ℝ} (hlo : (g.lo.val : ℝ) ≤ a)
    (hhi : a ≤ (g.hi.val : ℝ)) : ∀ slots : List (ℕ × ℕ), g.denseCount Dc slots ≤
      (slots.filter fun w => decide (Dc.real a ≤ (g.edge w.1).real a)).length
  | [] => by simp [Group.denseCount]
  | w :: ws => by
    have ih := Group.denseCount_le (Dc := Dc) hlo hhi ws
    unfold Group.denseCount at ih ⊢
    rw [List.foldr_cons, List.filter_cons]
    cases h : g.affLe Dc (g.edge w.1)
    · rw [Bool.cond_false]
      split_ifs
      · rw [List.length_cons]
        omega
      · exact ih
    · rw [Bool.cond_true, ite_eq_left (decide_eq_true (Group.affLe_real h hlo hhi)),
        List.length_cons]
      omega

/-! ## Rows -/

/-- The Lev prefix of a Lev row at the scale `a`. -/
noncomputable def Row.levReal (g : Group) (a : ℝ) : Row → ℝ
  | .lev i => T7.levPrefix (7 / 20) (7 / 20) (2 / 15) ((g.edge i).real a)
  | _ => 0

/-- **Row soundness.** At a scale of a checked group, a checked row that holds bounds the bin
masses its coefficients select by its cost. -/
theorem Row.sound {g : Group} {c : Cell} {P : ℝ → ℝ} {a : ℝ} (hg : g.ok = true)
    (hzero : ∀ z ≤ a, P z = 0) (hlo : (g.lo.val : ℝ) ≤ a) (hhi : a ≤ (g.hi.val : ℝ))
    {row : Row} (hok : row.ok g c = true) (hrow : row.Holds g c P a) :
    ∑ r ∈ Finset.range g.K, ((row.coef g.K r).val : ℝ) *
      (P ((g.edge r).real a) - P ((g.edge (r + 1)).real a)) ≤
      costReal (row.cost g c) a + row.levReal g a := by
  obtain ⟨-, hEK, -⟩ := Group.edges_real hg hlo hhi
  have hwin {k : ℕ} {w : ℕ × ℕ} (hw : g.windowOK k w = true) :=
    Group.sum_window hzero hlo hhi hEK hw
  have hsum {i j : ℕ} (hij : i ≤ j) (hj : j ≤ g.K) :
      ∑ r ∈ Finset.range g.K, (ind i j r : ℝ) *
        (P ((g.edge r).real a) - P ((g.edge (r + 1)).real a)) =
        P ((g.edge i).real a) - P ((g.edge j).real a) := by
    rw [sum_ind_mul (fun r => P ((g.edge r).real a)) hij, min_eq_left (hij.trans hj),
      min_eq_left hj]
  cases row with
  | half four i i' =>
    simp only [Row.ok, Bool.and_eq_true, Nat.ble_eq] at hok
    obtain ⟨⟨hii, hiK⟩, hL⟩ := hok
    rcases hcase : (c.case four).1 with _ | L
    · simp [hcase] at hL
    simp only [hcase] at hL
    have h := hrow L hcase (Group.affLe_real hL hlo hhi)
    simp only [Row.coef, SQ.val_ofNat, Rat.cast_natCast]
    rw [hsum hii hiK]
    simp only [Row.cost, Row.levReal, costReal, List.map_nil, List.sum_nil, add_zero,
      Aff.real_smul, Aff.real_sub]
    have hρ : ((rho four).val : ℝ) = rhoReal four := by
      cases four <;> norm_num [rho, rhoReal, val_frac]
    rw [hρ]
    exact h
  | dword four slots =>
    simp only [Row.ok, Bool.and_eq_true, List.all_eq_true] at hok
    obtain ⟨⟨hslots, htop⟩, hD⟩ := hok
    rcases hcase : (c.case four).2 with _ | Dc
    · simp [hcase] at hD
    simp only [hcase, Nat.ble_eq] at hD
    have htop' := Group.affLe_real htop hlo hhi
    rw [Group.topSum_real, Aff.real_mk, SQ.val_ofNat] at htop'
    simp only [Nat.cast_one, Rat.cast_one, one_mul] at htop'
    have h := hrow Dc hcase htop' (hD.trans (Group.denseCount_le hlo hhi slots))
    simp only [Row.coef, SQ.val_ofNat, Rat.cast_natCast]
    rw [sum_slots (fun r => P ((g.edge r).real a)),
      List.map_congr_left fun w hw => hwin (hslots w hw)]
    simp only [Row.cost, Row.levReal, costReal, List.map_nil, List.sum_nil, add_zero,
      Aff.real_scale, SQ.val_ofNat, Nat.cast_one, Rat.cast_one, one_mul]
    exact h
  | pair w v =>
    simp only [Row.ok, Bool.and_eq_true] at hok
    simp only [Row.coef, SQ.val_ofNat]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib]
    rw [hwin hok.1, hwin hok.2]
    simp only [Row.cost, Row.levReal, costReal, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Aff.real_scale, Aff.real_sub, Aff.real_add, Aff.real_mk,
      val_frac _ two_pos, Nat.cast_one, one_mul]
    have h' : _ ≤ _ := hrow
    simp only [Group.edgeAt] at h'
    convert h' using 2 <;> ring_nf
  | pairY k w v =>
    simp only [Row.ok, Bool.and_eq_true] at hok
    simp only [Row.coef, SQ.val_ofNat]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib]
    rw [hwin hok.1.2, hwin hok.2]
    simp only [Row.cost, Row.levReal, costReal, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Aff.real_scale, Aff.real_sub, Aff.real_add, Aff.real_mk,
      val_frac _ two_pos]
    have h' : _ ≤ _ := hrow
    simp only [Group.edgeAt] at h'
    convert h' using 2 <;> ring_nf
  | growth i j h p gg l =>
    simp only [Row.ok, Bool.and_eq_true, Nat.ble_eq] at hok
    obtain ⟨⟨⟨⟨hij, hjK⟩, hgl⟩, hlK⟩, -⟩ := hok
    simp only [Row.coef, SQ.val_sub, SQ.val_ofNat]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc]
    rw [← Finset.mul_sum, hsum hij hjK, hsum hgl hlK]
    simp only [Row.cost, Row.levReal, costReal, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Aff.real_const, Aff.real_sub, Aff.real_add, Aff.real_smul,
      Aff.real_scale, SQ.val_ofNat]
    push_cast
    have h' : _ ≤ _ := hrow
    simp only [Group.edgeAt] at h'
    linarith
  | reflect i j h p gg l =>
    simp only [Row.ok, Bool.and_eq_true, Nat.ble_eq] at hok
    obtain ⟨⟨⟨⟨hij, hjK⟩, hgl⟩, hlK⟩, -⟩ := hok
    simp only [Row.coef, SQ.val_ofNat]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc]
    rw [← Finset.mul_sum, hsum hij hjK, hsum hgl hlK]
    simp only [Row.cost, Row.levReal, costReal, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Aff.real_const, Aff.real_sub, Aff.real_add, Aff.real_smul,
      Aff.real_scale, SQ.val_ofNat]
    push_cast
    have h' : _ ≤ _ := hrow
    simp only [Group.edgeAt] at h'
    linarith
  | pure k w =>
    simp only [Row.ok, Bool.and_eq_true, Nat.ble_eq] at hok
    obtain ⟨⟨⟨⟨-, hw⟩, h₁⟩, h₂⟩, h₃⟩ := hok
    have e₁ := Group.affLe_real h₁ hlo hhi
    have e₂ := Group.affLe_real h₂ hlo hhi
    have e₃ := Group.affLe_real h₃ hlo hhi
    simp only [Aff.real_scale, Aff.real_smul, Aff.real_mk, Aff.real_add, Aff.real_sub,
      Aff.real_const, SQ.val_ofNat] at e₁ e₂ e₃
    push_cast at e₁ e₂ e₃
    have h := hrow e₁ e₂ (by simp only [Group.edgeAt]; linarith)
    simp only [Group.edgeAt] at h
    simp only [Row.coef, SQ.val_ofNat, Rat.cast_natCast]
    rw [hwin hw]
    simp only [Row.cost, Row.levReal, costReal, List.map_nil, List.sum_nil, add_zero,
      Aff.real_scale, val_frac _ three_pos]
    linarith
  | g31 k j w v tail =>
    simp only [Row.ok, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨-, hj⟩, hw⟩, hv⟩, h₁⟩, h₂⟩, h₃⟩ := hok
    have e₁ := Group.affLe_real h₁ hlo hhi
    have e₂ := Group.affLe_real h₂ hlo hhi
    simp only [Aff.real_smul, Aff.real_mk, Aff.real_add, Aff.real_const, SQ.val_ofNat,
      Rat.cast_natCast, Nat.cast_one, Rat.cast_one] at e₁ e₂
    have e₃ : j = 2 → 2 * (g.edge v.1).real a ≤ 1 + k * a := by
      intro hj2
      rcases h₃ with h | h
      · omega
      · have e := Group.affLe_real h hlo hhi
        simp only [Aff.real_smul, Aff.real_mk, SQ.val_ofNat, Rat.cast_natCast, Nat.cast_one,
          Rat.cast_one] at e
        push_cast at e
        exact e
    have h := hrow hj e₁ e₂ e₃
    simp only [Row.coef, SQ.val_ofNat]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hwin hw, hwin hv]
    have hW : (cond tail (Aff.sub (g.edge w.1) (Aff.scale (SQ.ofNat 1)))
        (Aff.scale (SQ.ofNat k))).real a = if tail then (g.edge w.1).real a - a else k * a := by
      cases tail <;> simp [SQ.val_ofNat]
    have hc : (0 : ℝ) < 8 * (j + 1) := by positivity
    simp only [Row.cost, Row.levReal, costReal, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Aff.real_scale, Aff.real_smul, Aff.real_add, Aff.real_sub,
      Aff.real_const, SQ.val_ofNat, SQ.val_sub, hW,
      val_frac 1 (by positivity : 0 < 8 * (j + 1))]
    push_cast
    have hmax (X : ℝ) : max 0 X / (8 * (j + 1)) = max 0 (1 / (8 * (j + 1)) * X) := by
      rw [div_eq_inv_mul, one_div, mul_max_of_nonneg _ _ (inv_nonneg.mpr hc.le), mul_zero]
    rw [hmax] at h
    refine h.trans (add_le_add le_rfl (max_le_max le_rfl (le_of_eq ?_)))
    simp only [Group.edgeAt]
    ring
  | dcap i =>
    simp only [Row.ok, Bool.and_eq_true, Nat.blt_eq] at hok
    obtain ⟨hiK, hπ⟩ := hok
    rcases hdon : c.donor with _ | π
    · simp [hdon] at hπ
    have h := hrow π hdon
    simp only [Row.coef, SQ.val_ofNat, Rat.cast_natCast]
    rw [hsum hiK.le le_rfl, hEK, hzero a le_rfl, sub_zero]
    simp only [Row.cost, Row.levReal, costReal, hdon, Option.getD_some, List.map_nil,
      List.sum_nil, add_zero]
    exact h
  | lev i =>
    simp only [Row.ok, Nat.blt_eq] at hok
    simp only [Row.coef, SQ.val_ofNat, Rat.cast_natCast]
    rw [hsum hok.le le_rfl, hEK, hzero a le_rfl, sub_zero]
    simp only [Row.cost, Row.levReal, costReal, Aff.real_const, SQ.val_ofNat, List.map_nil,
      List.sum_nil, add_zero, Nat.cast_zero, Rat.cast_zero, zero_add]
    exact hrow

/-- The pair cap at the least scale holds by the period caps. -/
theorem Row.holds_pair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : 0 < a) (hcaps : PeriodCaps U S P) {g : Group}
    {c : Cell} (hg : g.ok = true) (hlo : (g.lo.val : ℝ) ≤ a) (hhi : a ≤ (g.hi.val : ℝ))
    {w v : ℕ × ℕ} (hok : (Row.pair w v).ok g c = true) : (Row.pair w v).Holds g c P a := by
  obtain ⟨-, hEK, hE⟩ := Group.edges_real hg hlo hhi
  simp only [Row.ok, Bool.and_eq_true, Group.windowOK, Nat.blt_eq, Nat.ble_eq] at hok
  have hpos {i : ℕ} (hi : i ≤ g.K) : 0 ≤ (g.edge i).real a :=
    ha.le.trans (hEK.symm.le.trans (hE i g.K hi le_rfl))
  have hcap := (hcaps _ _ (actualPeriod_mul hP ha (p := 1) le_rfl)).2 _ _
    (hpos (hok.1.1.1.le.trans hok.1.1.2)) (hpos (hok.2.1.1.le.trans hok.2.1.2))
  simp only [Nat.cast_one, one_mul] at hcap
  exact hcap

/-- The pair cap at the period `k x` holds by the period caps. -/
theorem Row.holds_pairY {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : 0 < a) (hcaps : PeriodCaps U S P) {g : Group}
    {c : Cell} (hg : g.ok = true) (hlo : (g.lo.val : ℝ) ≤ a) (hhi : a ≤ (g.hi.val : ℝ))
    {k : ℕ} {w v : ℕ × ℕ} (hok : (Row.pairY k w v).ok g c = true) :
    (Row.pairY k w v).Holds g c P a := by
  obtain ⟨-, hEK, hE⟩ := Group.edges_real hg hlo hhi
  simp only [Row.ok, Bool.and_eq_true, Group.windowOK, Nat.blt_eq, Nat.ble_eq] at hok
  have hpos {i : ℕ} (hi : i ≤ g.K) : 0 ≤ (g.edge i).real a :=
    ha.le.trans (hEK.symm.le.trans (hE i g.K hi le_rfl))
  exact (hcaps _ _ (actualPeriod_mul hP ha hok.1.1)).2 _ _
    (hpos (hok.1.2.1.1.le.trans hok.1.2.1.2)) (hpos (hok.2.1.1.le.trans hok.2.1.2))

/-- The growth row holds for every profile. -/
theorem Row.holds_growth {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : 0 < a) {g : Group} {c : Cell} (hg : g.ok = true)
    (hlo : (g.lo.val : ℝ) ≤ a) (hhi : a ≤ (g.hi.val : ℝ)) {i j h p gg l : ℕ}
    (hok : (Row.growth i j h p gg l).ok g c = true) :
    (Row.growth i j h p gg l).Holds g c P a := by
  obtain ⟨-, hEK, hE⟩ := Group.edges_real hg hlo hhi
  simp only [Row.ok, Bool.and_eq_true, Nat.ble_eq] at hok
  obtain ⟨⟨⟨⟨hij, hjK⟩, -⟩, -⟩, hh⟩ := hok
  exact growthRow hP.toIsProfile (leastPositive_actualPeriod hP ha) hh p
    (ha.le.trans (hEK.symm.le.trans (hE j g.K hjK le_rfl))) (hE i j hij hjK) _ _

/-- The reflect row holds for every profile. -/
theorem Row.holds_reflect {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : 0 < a) {g : Group} {c : Cell} (hg : g.ok = true)
    (hlo : (g.lo.val : ℝ) ≤ a) (hhi : a ≤ (g.hi.val : ℝ)) {i j h p gg l : ℕ}
    (hok : (Row.reflect i j h p gg l).ok g c = true) :
    (Row.reflect i j h p gg l).Holds g c P a := by
  obtain ⟨-, hEK, hE⟩ := Group.edges_real hg hlo hhi
  simp only [Row.ok, Bool.and_eq_true, Nat.ble_eq] at hok
  obtain ⟨⟨⟨⟨hij, hjK⟩, hgl⟩, hlK⟩, hh⟩ := hok
  have hrow := reflectRow hP.toIsProfile hP.omits (leastPositive_actualPeriod hP ha) hh p
    (ha.le.trans (hEK.symm.le.trans (hE j g.K hjK le_rfl))) (hE i j hij hjK)
    (ha.le.trans (hEK.symm.le.trans (hE l g.K hlK le_rfl))) (hE gg l hgl hlK)
  simp only [Row.Holds, Group.edgeAt]
  linarith

/-! ## Costs -/

/-- A checked Lev prefix has a positive height. -/
theorem plevOK_pos {t : NQ} (h : T7Windows.Kernel.plevOK t = true) : (0 : ℝ) < t.val := by
  simp only [T7Windows.Kernel.plevOK, T7Windows.Kernel.levIndexOK, Bool.and_eq_true,
    NQ.lt_iff, NQ.val_nsmul, NQ.val_ofNat] at h
  have h₁ := h.1.1.2
  rcases (NQ.val_nonneg t).lt_or_eq with ht | ht
  · exact_mod_cast ht
  · rw [← ht, mul_zero] at h₁
    norm_num at h₁

/-- The Lev prefix of a row at a scale between two knots where it is checked is at most the
interpolation of its knot values. -/
theorem Row.levReal_lerp_le {g : Group} {row : Row} {x₀ x₁ : NQ} (h₀ : row.levOK g x₀ = true)
    (h₁ : row.levOK g x₁ = true) {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1) :
    row.levReal g (lerp μ x₀.val x₁.val) ≤
      lerp μ ((row.levCost g x₀).val : ℝ) ((row.levCost g x₁).val : ℝ) := by
  cases row with
  | lev i =>
    simp only [Row.levOK] at h₀ h₁
    have hv (x : NQ) (h : T7Windows.Kernel.plevOK (SQ.toNQ ((g.edge i).eval x)) = true) :
        0 < (g.edge i).real x.val ∧ (((Row.lev i).levCost g x).val : ℝ) =
          T7.levPrefix (7 / 20) (7 / 20) (2 / 15) ((g.edge i).real x.val) := by
      have hp := plevOK_pos h
      have ht : ((SQ.toNQ ((g.edge i).eval x)).val : ℝ) = max ((g.edge i).real x.val) 0 := by
        rw [SQ.toNQ, NQ.val_tsub, Rat.cast_max, Rat.cast_zero, ← Aff.eval_val]
        rfl
      have hpos : 0 < (g.edge i).real x.val := by
        rw [ht] at hp
        rcases lt_max_iff.mp hp with hp | hp
        · exact hp
        · exact absurd hp (lt_irrefl 0)
      refine ⟨hpos, ?_⟩
      rw [Row.levCost, SQ.val_ofNQ, T7Windows.val_plevQ hp h, ht, max_eq_left hpos.le]
    obtain ⟨hp₀, he₀⟩ := hv x₀ h₀
    obtain ⟨hp₁, he₁⟩ := hv x₁ h₁
    rw [he₀, he₁, Row.levReal, Aff.real_lerp]
    have hconv := (T7.convexOn_levPrefix (by norm_num : (0 : ℝ) ≤ 7 / 20)
      (by norm_num : (0 : ℝ) ≤ 7 / 20) (by norm_num : (0 : ℝ) ≤ 2 / 15)).2
      (Set.mem_Ioi.mpr hp₀) (Set.mem_Ioi.mpr hp₁) (sub_nonneg.mpr hμ₁) hμ₀ (by ring)
    simpa only [smul_eq_mul, lerp] using hconv
  | _ => simp [Row.levReal, Row.levCost, SQ.val_ofNat, lerp]

/-- The checker's row cost at a knot. -/
theorem Cell.rowsCost_val (c : Cell) (g : Group) (x : NQ) :
    ((c.rowsCost g x).val : ℝ) = (c.rows.map fun r => (r.2.val : ℝ) *
      (costReal (r.1.cost g c) x.val + (r.1.levCost g x).val)).sum := by
  unfold Cell.rowsCost
  generalize c.rows = rs
  induction rs with
  | nil => simp [SQ.val_ofNat]
  | cons r rs ih =>
    rw [List.foldr_cons, SQ.val_add, SQ.val_mul, SQ.val_add, SQ.val_ofNQ, Rat.cast_add,
      Rat.cast_mul, Rat.cast_add, costAt_val, ih, List.map_cons, List.sum_cons]

/-- The weighted cost of the rows at a scale between two knots where their Lev prefixes are
checked is at most the interpolation of their knot values. -/
theorem rows_lerp_le (g : Group) (c : Cell) {x₀ x₁ : NQ} {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1) :
    ∀ rs : List (Row × NQ), rs.all (fun r => r.1.levOK g x₀) = true →
      rs.all (fun r => r.1.levOK g x₁) = true →
      (rs.map fun r => (r.2.val : ℝ) * (costReal (r.1.cost g c) (lerp μ x₀.val x₁.val) +
          r.1.levReal g (lerp μ x₀.val x₁.val))).sum ≤
        lerp μ (rs.map fun r => (r.2.val : ℝ) *
            (costReal (r.1.cost g c) x₀.val + (r.1.levCost g x₀).val)).sum
          (rs.map fun r => (r.2.val : ℝ) *
            (costReal (r.1.cost g c) x₁.val + (r.1.levCost g x₁).val)).sum
  | [], _, _ => by simp [lerp]
  | r :: rs, h₀, h₁ => by
    simp only [List.all_cons, Bool.and_eq_true] at h₀ h₁
    have ih := rows_lerp_le g c hμ₀ hμ₁ rs h₀.2 h₁.2
    have hw : (0 : ℝ) ≤ r.2.val := by exact_mod_cast NQ.val_nonneg r.2
    have hc := costReal_lerp_le (r.1.cost g c) hμ₀ hμ₁ x₀.val x₁.val
    have hl := Row.levReal_lerp_le h₀.1 h₁.1 hμ₀ hμ₁
    have := mul_le_mul_of_nonneg_left (add_le_add hc hl) hw
    simp only [List.map_cons, List.sum_cons]
    unfold lerp at ih this ⊢
    nlinarith

/-- The value of the weighted coefficients of the rows. -/
theorem Cell.rowsCoef_val (c : Cell) (K r : ℕ) :
    ((c.rowsCoef K r).val : ℝ) = (c.rows.map fun w => (w.2.val : ℝ) * (w.1.coef K r).val).sum := by
  unfold Cell.rowsCoef
  generalize c.rows = rs
  induction rs with
  | nil => simp [SQ.val_ofNat]
  | cons w ws ih =>
    rw [List.foldr_cons, SQ.val_add, SQ.val_mul, SQ.val_ofNQ, Rat.cast_add, Rat.cast_mul, ih,
      List.map_cons, List.sum_cons]

/-- The weighted rows bound the masses their coefficients weight. -/
theorem sum_rows_le {K : ℕ} {Δ : ℕ → ℝ} {C : Row × NQ → ℝ} : ∀ {rs : List (Row × NQ)},
    (∀ w ∈ rs, ∑ r ∈ Finset.range K, ((w.1.coef K r).val : ℝ) * Δ r ≤ C w) →
    ∑ r ∈ Finset.range K, (rs.map fun w => (w.2.val : ℝ) * (w.1.coef K r).val).sum * Δ r ≤
      (rs.map fun w => (w.2.val : ℝ) * C w).sum
  | [], _ => by simp
  | w :: ws, h => by
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum]
    have h₁ := mul_le_mul_of_nonneg_left (h w (List.mem_cons_self ..))
      (by exact_mod_cast NQ.val_nonneg w.2 : (0 : ℝ) ≤ w.2.val)
    have h₂ := sum_rows_le (rs := ws) fun w' hw' => h w' (List.mem_cons_of_mem _ hw')
    linarith

/-! ## A cell -/

/-- **Soundness of a phase cell.** A cell checked against its checked group bounds
`P(23/60)` by `1/12` at every least scale in the scale interval of the group, along targets
divisible by `420` where the period caps hold, when its rows hold. -/
theorem Cell.sound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hcaps : PeriodCaps U S P) (h420 : ∀ᶠ n in U, 420 ∣ n)
    {g : Group} {c : Cell} (hg : g.ok = true) (hc : c.ok g = true)
    (hlo : (g.lo.val : ℝ) ≤ a) (hhi : a ≤ (g.hi.val : ℝ))
    (hrows : ∀ r ∈ c.rows, r.1.Holds g c P a) : P (cutoff.val : ℝ) ≤ (bench.val : ℝ) := by
  by_contra! hB
  have hg' := hg
  simp only [Group.ok, Bool.and_eq_true] at hg'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlo0, hlohi⟩, -⟩, -⟩, -⟩, hx₀⟩, -⟩, -⟩, hx₁⟩, hsort⟩, -⟩, hframes⟩, hcfg⟩,
    hsubs⟩ := hg'
  rw [List.all_eq_true] at hframes
  have hc' := hc
  simp only [Cell.ok, Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨⟨⟨⟨hrowsok, hwden⟩, -⟩, hres⟩, hvlen⟩, hvalues⟩, hbounds⟩ := hc'
  have hwden' := Nat.le_of_ble_eq_true hwden
  have hw : (0 : ℝ) < c.wden := by exact_mod_cast hwden'
  -- the scale
  have ha : 0 < a := by
    have := (Rat.cast_lt (K := ℝ)).mpr ((NQ.lt_iff _ _).mp hlo0)
    rw [NQ.val_ofNat, Nat.cast_zero, Rat.cast_zero] at this
    exact this.trans_le hlo
  have hzero : ∀ z ≤ a, P z = 0 := fun z hz =>
    profileZeroBelowScale U S P a hP.toIsProfile hP.scale z hz
  obtain ⟨hE0, hEK, hE⟩ := Group.edges_real hg hlo hhi
  -- a subcell holding `a`
  have hx₀' := (Rat.cast_le (K := ℝ)).mpr ((NQ.le_iff _ _).mp hx₀)
  have hx₁' := (Rat.cast_le (K := ℝ)).mpr ((NQ.le_iff _ _).mp hx₁)
  have hlohi' := (Rat.cast_lt (K := ℝ)).mpr ((NQ.lt_iff _ _).mp hlohi)
  obtain ⟨f₀, hf₀, f₁, hf₁, sub, hsub, -, hlt, ha₀, ha₁, hb⟩ := Group.exists_subcell hsubs hsort
    (hx₀'.trans hlo) (hhi.trans hx₁') (hx₀'.trans_lt (hlohi'.trans_le hx₁'))
  obtain ⟨hb₀, hb₁⟩ := hb c hbounds
  set μ := (a - f₀.x.val) / ((f₁.x.val : ℝ) - f₀.x.val) with hμ
  have hd : (0 : ℝ) < (f₁.x.val : ℝ) - f₀.x.val := sub_pos.mpr hlt
  have hμ₀ : 0 ≤ μ := div_nonneg (sub_nonneg.mpr ha₀) hd.le
  have hμ₁ : μ ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hμa : a = lerp μ f₀.x.val f₁.x.val := by
    rw [hμ, lerp]
    field_simp
    ring
  -- the residual weights
  have hphase := Group.phase_le hP ha hcaps h420 hB hcfg hwden' hvalues
    (Nat.eq_of_beq_eq_true hvlen) hE (by rw [hEK]; exact ha.le) hsub (hframes f₀ hf₀)
    (hframes f₁ hf₁) hμ₀ hμ₁ hμa
  have hwsum : ∀ r < g.K,
      ∑ _ρ ∈ Finset.range 2, c.weightReal r = 1 - ((c.rowsCoef g.K r).val : ℝ) := by
    intro r hr
    have h := (List.all_eq_true.mp hres) r (List.mem_range.mpr hr)
    simp only [Bool.and_eq_true, SQ.le_iff] at h
    have heq := le_antisymm h.1 h.2
    rw [SQ.val_nsmul, SQ.val_nsmul, SQ.val_sub, SQ.val_sub, SQ.val_ofNat, SQ.val_ofNat,
      SQ.val_ofNat] at heq
    have heq' := congrArg (Rat.cast (K := ℝ)) heq
    push_cast at heq'
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Cell.weightReal, sv]
    push_cast
    field_simp
    linarith
  rw [Finset.sum_congr rfl fun r hr => by rw [hwsum r (Finset.mem_range.mp hr)]] at hphase
  simp only [Cell.rowsCoef_val, sub_mul, one_mul, Finset.sum_sub_distrib] at hphase
  -- the rows
  have hrowsle := sum_rows_le (K := g.K)
    (Δ := fun r => P ((g.edge r).real a) - P ((g.edge (r + 1)).real a))
    (C := fun w => costReal (w.1.cost g c) a + w.1.levReal g a) (rs := c.rows)
    fun w hw => Row.sound hg hzero hlo hhi ((List.all_eq_true.mp hrowsok) w hw) (hrows w hw)
  beta_reduce at hrowsle
  -- the bounds at both knots
  have hknot {fr : Frame} (hfr : fr ∈ g.frames) {cuts : List ℕ}
      (hb : c.boundOK g fr cuts sub.cfgs = true) :
      c.rows.all (fun r => r.1.levOK g fr.x) = true ∧
        (c.rows.map fun r => (r.2.val : ℝ) * (costReal (r.1.cost g c) fr.x.val +
            (r.1.levCost g fr.x).val)).sum +
          (phaseSum c.values cuts sub.cfgs : ℝ) / (c.wden * fr.Q) ≤ bench.val := by
    simp only [Cell.boundOK, Bool.and_eq_true, SQ.le_iff] at hb
    refine ⟨hb.1, ?_⟩
    have hQ := (Group.frameOK_real (hframes fr hfr)).1
    have hb' := (Rat.cast_le (K := ℝ)).mpr hb.2
    rw [SQ.val_add, SQ.val_ofNQ, SQ.val_ofNQ, NQ.val_ofFrac _ (Nat.mul_pos hwden' hQ),
      Rat.cast_add, Cell.rowsCost_val] at hb'
    push_cast at hb'
    exact hb'
  obtain ⟨hl₀, hk₀⟩ := hknot hf₀ hb₀
  obtain ⟨hl₁, hk₁⟩ := hknot hf₁ hb₁
  have hcost := rows_lerp_le g c hμ₀ hμ₁ c.rows hl₀ hl₁
  rw [← hμa] at hcost
  -- the bins telescope to the prefix mass at the cutoff
  have htel := Finset.sum_range_sub' (fun r => P ((g.edge r).real a)) g.K
  simp only [hE0, hEK, hzero a le_rfl, sub_zero, Finset.sum_sub_distrib] at htel
  have hfin := lerp_le hμ₀ hμ₁ hk₀ hk₁
  rw [lerp_add, lerp_const] at hfin
  linarith

end Erdos361.Certificates.T7Phase
