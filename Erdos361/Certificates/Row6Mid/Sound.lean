module

public import Erdos361.Certificates.Row6Mid.Phase
public import Erdos361.Certificates.Row6Mid.Rows
public import Erdos361.Certificates.T7Phase.Sound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Soundness of the row 6 mid-range cells

`Cell.sound`: a cell checked against its checked group bounds `P(37/84)` by `3/28` at every
least scale `a` in the scale interval of the group, along targets divisible by `420` with the
pair caps at the actual periods below `1`, when its rows hold for the profile (`Row.Holds`). The
pair, growth and reflect rows hold for every such profile given the pair cap at the least scale
(`Row.holds_pair`, `Row.holds_growth`, `Row.holds_reflect`). The row 6 hypotheses supply the
triple, density, pure and repeated-slot rows.

The proof is that of `T7Phase.Cell.sound`. At `a` the gates of the rows hold, since they are
affine and checked at both ends. Each row bounds the bin masses its coefficients select by its
cost at `a` (`Row.sound`). The costs are convex in `a`, so the weighted rows give at most the
interpolation of their knot values. The residual weights give at most the interpolated strip
sums (`phase_le`). The bins telescope to `P(37/84)`, and the bound at both knots of the subcell
gives `3/28`. A tiling covers its range with such cells (`Tiling.sound`). -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Certificates.Row6Mid

open Erdos361 Erdos361.Shared
open Cert8A (Aff Frame costReal costReal_lerp_le costAt_val ind sum_ind_mul val_frac sv phaseSum
  lerp lerp_le lerp_add lerp_const)
open T7Phase (Group affEq affEq_real sum_slots)

/-- At a scale of a checked group the edges decrease from the cutoff to the scale. -/
theorem edges_real {s B : NQ} {g : Group} (hg : groupOKAt s B g = true) {a : ℝ} (hlo : (g.lo.val : ℝ) ≤ a)
    (hhi : a ≤ (g.hi.val : ℝ)) :
    (g.edge 0).real a = s.val ∧ (g.edge g.K).real a = a ∧
      ∀ i j, i ≤ j → j ≤ g.K → (g.edge j).real a ≤ (g.edge i).real a := by
  simp only [groupOKAt, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, h0⟩, hK⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hstep⟩, -⟩, -⟩, -⟩ := hg
  refine ⟨?_, ?_, fun i j hij hj => ?_⟩
  · rw [affEq_real h0, Aff.real_const, SQ.val_ofNQ]
  · rw [affEq_real hK, Aff.real_scale, SQ.val_ofNat]
    simp
  · induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
      exact (T7Phase.Group.affLe_real (hstep j (by omega)) hlo hhi).trans (ih (by omega))

/-- The triple budget at the scale `a`. -/
theorem sigma_real (s : NQ) (q : ℕ) (a : ℝ) : (sigmaAt s q).real a = 3 * (s.val : ℝ) - q * a := by
  simp only [sigmaAt, Aff.real_mk, SQ.val_nsmul, SQ.val_ofNQ, SQ.val_negate, SQ.val_ofNat]
  push_cast
  ring

/-- The purity height at the scale `a`. -/
theorem height_real (s : NQ) (q : ℕ) (a : ℝ) : (heightAt s q).real a = 1 - 3 * (s.val : ℝ) + (q + 2) * a := by
  simp only [heightAt, Aff.real_mk, SQ.val_sub, SQ.val_nsmul, SQ.val_ofNQ, SQ.val_ofNat]
  push_cast
  ring

/-! ## Rows -/

/-- **Row soundness.** At a scale of a checked group, a checked row that holds bounds the bin
masses its coefficients select by its cost. -/
theorem Row.sound {s B : NQ} {g : Group} {c : Cell} {P : ℝ → ℝ} {a : ℝ} (hg : groupOKAt s B g = true)
    (hzero : ∀ z ≤ a, P z = 0) (hlo : (g.lo.val : ℝ) ≤ a) (hhi : a ≤ (g.hi.val : ℝ))
    {row : Row} (hok : row.okAt s g c = true) (hrow : row.HoldsAt (s.val : ℝ) g c P a) :
    ∑ r ∈ Finset.range g.K, ((row.coef r).val : ℝ) *
      (P ((g.edge r).real a) - P ((g.edge (r + 1)).real a)) ≤ costReal (row.cost g) a := by
  obtain ⟨-, hEK, hE⟩ := edges_real hg hlo hhi
  have hwin {k : ℕ} {w : ℕ × ℕ} (hw : g.windowOK k w = true) :=
    T7Phase.Group.sum_window hzero hlo hhi hEK hw
  have hsum {i j : ℕ} (hij : i ≤ j) (hj : j ≤ g.K) :
      ∑ r ∈ Finset.range g.K, (ind i j r : ℝ) *
        (P ((g.edge r).real a) - P ((g.edge (r + 1)).real a)) =
        P ((g.edge i).real a) - P ((g.edge j).real a) := by
    rw [sum_ind_mul (fun r => P ((g.edge r).real a)) hij, min_eq_left (hij.trans hj),
      min_eq_left hj]
  have hEa {i : ℕ} (hi : i ≤ g.K) : a ≤ (g.edge i).real a :=
    hEK.symm.le.trans (hE i g.K hi le_rfl)
  have htop {k : ℕ} {w : ℕ × ℕ} (hw : g.windowOK k w = true) : w.1 ≤ g.K := by
    simp only [T7Phase.Group.windowOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hw
    omega
  cases row with
  | pair w v =>
    simp only [Row.okAt, Bool.and_eq_true] at hok
    simp only [Row.coef, SQ.val_ofNat]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib]
    rw [hwin hok.1, hwin hok.2]
    simp only [Row.cost, costReal, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Aff.real_scale, Aff.real_sub, Aff.real_add, Aff.real_mk,
      val_frac _ two_pos, Nat.cast_one, one_mul]
    have h' : _ ≤ _ := hrow
    simp only [T7Phase.Group.edgeAt] at h'
    convert h' using 2 <;> ring_nf
  | growth i j h p gg l =>
    simp only [Row.okAt, Bool.and_eq_true, Nat.ble_eq] at hok
    obtain ⟨⟨⟨⟨hij, hjK⟩, hgl⟩, hlK⟩, -⟩ := hok
    simp only [Row.coef, SQ.val_sub, SQ.val_ofNat]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc]
    rw [← Finset.mul_sum, hsum hij hjK, hsum hgl hlK]
    simp only [Row.cost, costReal, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Aff.real_const, Aff.real_sub, Aff.real_add, Aff.real_smul,
      Aff.real_scale, SQ.val_ofNat]
    push_cast
    have h' : _ ≤ _ := hrow
    simp only [T7Phase.Group.edgeAt] at h'
    linarith
  | reflect i j h p gg l =>
    simp only [Row.okAt, Bool.and_eq_true, Nat.ble_eq] at hok
    obtain ⟨⟨⟨⟨hij, hjK⟩, hgl⟩, hlK⟩, -⟩ := hok
    simp only [Row.coef, SQ.val_ofNat]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc]
    rw [← Finset.mul_sum, hsum hij hjK, hsum hgl hlK]
    simp only [Row.cost, costReal, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Aff.real_const, Aff.real_sub, Aff.real_add, Aff.real_smul,
      Aff.real_scale, SQ.val_ofNat]
    push_cast
    have h' : _ ≤ _ := hrow
    simp only [T7Phase.Group.edgeAt] at h'
    linarith
  | pure k w =>
    simp only [Row.okAt, Bool.and_eq_true, Nat.ble_eq] at hok
    obtain ⟨⟨⟨⟨-, hw⟩, h₁⟩, h₂⟩, h₃⟩ := hok
    have e₁ := T7Phase.Group.affLe_real h₁ hlo hhi
    have e₂ := T7Phase.Group.affLe_real h₂ hlo hhi
    have e₃ := T7Phase.Group.affLe_real h₃ hlo hhi
    simp only [Aff.real_scale, Aff.real_smul, Aff.real_mk, Aff.real_add, Aff.real_sub,
      Aff.real_const, SQ.val_ofNat] at e₁ e₂ e₃
    push_cast at e₁ e₂ e₃
    have h := hrow e₁ e₂ (by simp only [T7Phase.Group.edgeAt]; linarith)
    simp only [T7Phase.Group.edgeAt] at h
    simp only [Row.coef, SQ.val_ofNat, Rat.cast_natCast]
    rw [hwin hw]
    simp only [Row.cost, costReal, List.map_nil, List.sum_nil, add_zero,
      Aff.real_scale, val_frac _ three_pos]
    linarith
  | g31 k j w v tail =>
    simp only [Row.okAt, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨-, hj⟩, hw⟩, hv⟩, h₁⟩, h₂⟩, h₃⟩ := hok
    have e₁ := T7Phase.Group.affLe_real h₁ hlo hhi
    have e₂ := T7Phase.Group.affLe_real h₂ hlo hhi
    simp only [Aff.real_smul, Aff.real_mk, Aff.real_add, Aff.real_const, SQ.val_ofNat,
      Rat.cast_natCast, Nat.cast_one, Rat.cast_one] at e₁ e₂
    have e₃ : j = 2 → 2 * (g.edge v.1).real a ≤ 1 + k * a := by
      intro hj2
      rcases h₃ with h | h
      · omega
      · have e := T7Phase.Group.affLe_real h hlo hhi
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
    simp only [Row.cost, costReal, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Aff.real_scale, Aff.real_smul, Aff.real_add, Aff.real_sub,
      Aff.real_const, SQ.val_ofNat, SQ.val_sub, hW,
      val_frac 1 (by positivity : 0 < 8 * (j + 1))]
    push_cast
    have hmax (X : ℝ) : max 0 X / (8 * (j + 1)) = max 0 (1 / (8 * (j + 1)) * X) := by
      rw [div_eq_inv_mul, one_div, mul_max_of_nonneg _ _ (inv_nonneg.mpr hc.le), mul_zero]
    rw [hmax] at h
    refine h.trans (add_le_add le_rfl (max_le_max le_rfl (le_of_eq ?_)))
    simp only [T7Phase.Group.edgeAt]
    ring
  | triple u v w =>
    simp only [Row.okAt, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨hu, hv⟩, hw⟩, hq⟩ := hok
    rcases htq : c.tq with _ | q
    · simp [htq] at hq
    simp only [htq] at hq
    have e := T7Phase.Group.affLe_real hq hlo hhi
    rw [T7Phase.Group.topSum_real, sigma_real] at e
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at e
    have h := hrow q htq (hEa (htop hu)) (hEa (htop hv)) (hEa (htop hw))
      (by simp only [T7Phase.Group.edgeAt]; linarith)
    simp only [T7Phase.Group.edgeAt] at h
    simp only [Row.coef, SQ.val_ofNat]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib]
    rw [hwin hu, hwin hv, hwin hw]
    simp only [Row.cost, costReal, List.map_nil, List.sum_nil, add_zero, Aff.real_scale,
      SQ.val_ofNat, Nat.cast_one, Rat.cast_one, one_mul]
    exact h
  | dens i i' =>
    simp only [Row.okAt, Bool.and_eq_true, Nat.ble_eq] at hok
    obtain ⟨⟨hii, hiK⟩, hq⟩ := hok
    rcases hdq : c.dq with _ | q
    · simp [hdq] at hq
    simp only [hdq, Bool.and_eq_true] at hq
    have e₁ := T7Phase.Group.affLe_real hq.1 hlo hhi
    have e₂ := T7Phase.Group.affLe_real hq.2 hlo hhi
    rw [height_real] at e₁
    rw [sigma_real, Aff.real_mk, SQ.val_ofNat] at e₂
    push_cast at e₂
    have h := hrow q hdq (hEa hiK) (hE i i' hii hiK) e₁ (by linarith)
    simp only [T7Phase.Group.edgeAt] at h
    simp only [Row.coef, SQ.val_ofNat, Rat.cast_natCast]
    rw [hsum hii hiK]
    simp only [Row.cost, costReal, List.map_nil, List.sum_nil, add_zero, Aff.real_smul,
      Aff.real_sub, val_frac _ (by norm_num : 0 < 8)]
    linarith

/-- The pair cap at the least scale gives the pair rows. -/
theorem Row.holds_pair {s B : NQ} {P : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hcap : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      windowMass P a u + windowMass P a v ≤ a / 2 + max 0 (u + v - (1 + a) / 2))
    {g : Group} {c : Cell} (hg : groupOKAt s B g = true) (hlo : (g.lo.val : ℝ) ≤ a)
    (hhi : a ≤ (g.hi.val : ℝ)) {w v : ℕ × ℕ} (hok : (Row.pair w v).okAt s g c = true) :
    (Row.pair w v).HoldsAt (s.val : ℝ) g c P a := by
  obtain ⟨-, hEK, hE⟩ := edges_real hg hlo hhi
  simp only [Row.okAt, Bool.and_eq_true, T7Phase.Group.windowOK, Nat.blt_eq, Nat.ble_eq] at hok
  have hpos {i : ℕ} (hi : i ≤ g.K) : 0 ≤ (g.edge i).real a :=
    ha.le.trans (hEK.symm.le.trans (hE i g.K hi le_rfl))
  exact hcap _ _ (hpos (hok.1.1.1.le.trans hok.1.1.2)) (hpos (hok.2.1.1.le.trans hok.2.1.2))

/-- The growth row holds for every profile. -/
theorem Row.holds_growth {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} {s B : NQ}
    (hP : StandingProfile U S P a) (ha : 0 < a) {g : Group} {c : Cell} (hg : groupOKAt s B g = true)
    (hlo : (g.lo.val : ℝ) ≤ a) (hhi : a ≤ (g.hi.val : ℝ)) {i j h p gg l : ℕ}
    (hok : (Row.growth i j h p gg l).okAt s g c = true) :
    (Row.growth i j h p gg l).HoldsAt (s.val : ℝ) g c P a := by
  obtain ⟨-, hEK, hE⟩ := edges_real hg hlo hhi
  simp only [Row.okAt, Bool.and_eq_true, Nat.ble_eq] at hok
  obtain ⟨⟨⟨⟨hij, hjK⟩, -⟩, -⟩, hh⟩ := hok
  exact growthRow hP.toIsProfile (leastPositive_actualPeriod hP ha) hh p
    (ha.le.trans (hEK.symm.le.trans (hE j g.K hjK le_rfl))) (hE i j hij hjK) _ _

/-- The reflect row holds for every profile. -/
theorem Row.holds_reflect {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} {s B : NQ}
    (hP : StandingProfile U S P a) (ha : 0 < a) {g : Group} {c : Cell} (hg : groupOKAt s B g = true)
    (hlo : (g.lo.val : ℝ) ≤ a) (hhi : a ≤ (g.hi.val : ℝ)) {i j h p gg l : ℕ}
    (hok : (Row.reflect i j h p gg l).okAt s g c = true) :
    (Row.reflect i j h p gg l).HoldsAt (s.val : ℝ) g c P a := by
  obtain ⟨-, hEK, hE⟩ := edges_real hg hlo hhi
  simp only [Row.okAt, Bool.and_eq_true, Nat.ble_eq] at hok
  obtain ⟨⟨⟨⟨hij, hjK⟩, hgl⟩, hlK⟩, hh⟩ := hok
  have hrow := reflectRow hP.toIsProfile hP.omits (leastPositive_actualPeriod hP ha) hh p
    (ha.le.trans (hEK.symm.le.trans (hE j g.K hjK le_rfl))) (hE i j hij hjK)
    (ha.le.trans (hEK.symm.le.trans (hE l g.K hlK le_rfl))) (hE gg l hgl hlK)
  simp only [Row.HoldsAt, T7Phase.Group.edgeAt]
  linarith

/-! ## Costs -/

/-- The checker's row cost at a knot. -/
theorem Cell.rowsCost_val (c : Cell) (g : Group) (x : NQ) :
    ((c.rowsCost g x).val : ℝ) =
      (c.rows.map fun r => (r.2.val : ℝ) * costReal (r.1.cost g) x.val).sum := by
  unfold Cell.rowsCost
  generalize c.rows = rs
  induction rs with
  | nil => simp [SQ.val_ofNat]
  | cons r rs ih =>
    rw [List.foldr_cons, SQ.val_add, SQ.val_mul, SQ.val_ofNQ, Rat.cast_add, Rat.cast_mul,
      costAt_val, ih, List.map_cons, List.sum_cons]

/-- The weighted cost of the rows at a scale between two knots is at most the interpolation
of their knot values. -/
theorem rows_lerp_le (g : Group) {x₀ x₁ : NQ} {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1) :
    ∀ rs : List (Row × NQ),
      (rs.map fun r => (r.2.val : ℝ) * costReal (r.1.cost g) (lerp μ x₀.val x₁.val)).sum ≤
        lerp μ (rs.map fun r => (r.2.val : ℝ) * costReal (r.1.cost g) x₀.val).sum
          (rs.map fun r => (r.2.val : ℝ) * costReal (r.1.cost g) x₁.val).sum
  | [] => by simp [lerp]
  | r :: rs => by
    have ih := rows_lerp_le g (x₀ := x₀) (x₁ := x₁) hμ₀ hμ₁ rs
    have hw : (0 : ℝ) ≤ r.2.val := by exact_mod_cast NQ.val_nonneg r.2
    have hc := costReal_lerp_le (r.1.cost g) hμ₀ hμ₁ x₀.val x₁.val
    have := mul_le_mul_of_nonneg_left hc hw
    simp only [List.map_cons, List.sum_cons]
    unfold lerp at ih this ⊢
    nlinarith

/-- The value of the weighted coefficients of the rows. -/
theorem Cell.rowsCoef_val (c : Cell) (r : ℕ) :
    ((c.rowsCoef r).val : ℝ) = (c.rows.map fun w => (w.2.val : ℝ) * (w.1.coef r).val).sum := by
  unfold Cell.rowsCoef
  generalize c.rows = rs
  induction rs with
  | nil => simp [SQ.val_ofNat]
  | cons w ws ih =>
    rw [List.foldr_cons, SQ.val_add, SQ.val_mul, SQ.val_ofNQ, Rat.cast_add, Rat.cast_mul, ih,
      List.map_cons, List.sum_cons]

/-- The weighted rows bound the masses their coefficients weight. -/
theorem sum_rows_le {K : ℕ} {Δ : ℕ → ℝ} {C : Row × NQ → ℝ} : ∀ {rs : List (Row × NQ)},
    (∀ w ∈ rs, ∑ r ∈ Finset.range K, ((w.1.coef r).val : ℝ) * Δ r ≤ C w) →
    ∑ r ∈ Finset.range K, (rs.map fun w => (w.2.val : ℝ) * (w.1.coef r).val).sum * Δ r ≤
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

/-- **Soundness of a mid-range cell.** A cell checked against its checked group bounds
`P(s)` by `B` at every least scale in the scale interval of the group, along targets
divisible by `420` with the pair caps at the actual periods below `1`, when its rows hold. -/
theorem Cell.soundAt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} {s B : NQ}
    (hP : StandingProfile U S P a) (hcaps : ShortCaps U S P) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs : 1 < 4 * (s.val : ℝ)) (hs₁ : (s.val : ℝ) < 1) (hB4 : 4 * (B.val : ℝ) < 1)
    (hBs : 2 * (B.val : ℝ) < s.val)
    {g : Group} {c : Cell} (hg : groupOKAt s B g = true) (hc : c.okAt s B g = true)
    (hlo : (g.lo.val : ℝ) ≤ a) (hhi : a ≤ (g.hi.val : ℝ))
    (hrows : ∀ r ∈ c.rows, r.1.HoldsAt (s.val : ℝ) g c P a) : P (s.val : ℝ) ≤ (B.val : ℝ) := by
  by_contra! hB
  have hg' := hg
  simp only [groupOKAt, Bool.and_eq_true] at hg'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlo0, hlohi⟩, -⟩, -⟩, -⟩, hx₀⟩, -⟩, -⟩, hx₁⟩, hsort⟩, -⟩, hframes⟩, hcfg⟩,
    hsubs⟩ := hg'
  rw [List.all_eq_true] at hframes
  have hc' := hc
  simp only [Cell.okAt, Bool.and_eq_true] at hc'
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
  obtain ⟨hE0, hEK, hE⟩ := edges_real hg hlo hhi
  have ha1 : a < 1 := by
    have := hE 0 g.K (Nat.zero_le _) le_rfl
    rw [hE0, hEK] at this
    exact this.trans_lt hs₁
  -- a subcell holding `a`
  have hx₀' := (Rat.cast_le (K := ℝ)).mpr ((NQ.le_iff _ _).mp hx₀)
  have hx₁' := (Rat.cast_le (K := ℝ)).mpr ((NQ.le_iff _ _).mp hx₁)
  have hlohi' := (Rat.cast_lt (K := ℝ)).mpr ((NQ.lt_iff _ _).mp hlohi)
  obtain ⟨f₀, hf₀, f₁, hf₁, sub, hsub, -, hlt, ha₀, ha₁, hb⟩ := exists_subcell (B := B) hsubs hsort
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
  have hphase := phase_le hP ha ha1 hcaps h420 hB hs hB4 hBs hcfg hwden' hvalues
    (Nat.eq_of_beq_eq_true hvlen) hE (by rw [hEK]; exact ha.le) hsub (hframes f₀ hf₀)
    (hframes f₁ hf₁) hμ₀ hμ₁ hμa
  have hwsum : ∀ r < g.K,
      ∑ _ρ ∈ Finset.range 2, c.weightReal r = 1 - ((c.rowsCoef r).val : ℝ) := by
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
    (C := fun w => costReal (w.1.cost g) a) (rs := c.rows)
    fun w hw => Row.sound hg hzero hlo hhi ((List.all_eq_true.mp hrowsok) w hw) (hrows w hw)
  beta_reduce at hrowsle
  -- the bounds at both knots
  have hknot {fr : Frame} (hfr : fr ∈ g.frames) {cuts : List ℕ}
      (hb : c.boundOKAt B g fr cuts sub.cfgs = true) :
      (c.rows.map fun r => (r.2.val : ℝ) * costReal (r.1.cost g) fr.x.val).sum +
          (phaseSum c.values cuts sub.cfgs : ℝ) / (c.wden * fr.Q) ≤ B.val := by
    simp only [Cell.boundOKAt, SQ.le_iff] at hb
    have hQ := (frameOK_real (hframes fr hfr)).1
    have hb' := (Rat.cast_le (K := ℝ)).mpr hb
    rw [SQ.val_add, SQ.val_ofNQ, SQ.val_ofNQ, NQ.val_ofFrac _ (Nat.mul_pos hwden' hQ),
      Rat.cast_add, Cell.rowsCost_val] at hb'
    push_cast at hb'
    exact hb'
  have hk₀ := hknot hf₀ hb₀
  have hk₁ := hknot hf₁ hb₁
  have hcost := rows_lerp_le g (x₀ := f₀.x) (x₁ := f₁.x) hμ₀ hμ₁ c.rows
  rw [← hμa] at hcost
  -- the bins telescope to the prefix mass at the cutoff
  have htel := Finset.sum_range_sub' (fun r => P ((g.edge r).real a)) g.K
  simp only [hE0, hEK, hzero a le_rfl, sub_zero, Finset.sum_sub_distrib] at htel
  have hfin := lerp_le hμ₀ hμ₁ hk₀ hk₁
  rw [lerp_add, lerp_const] at hfin
  linarith

/-- A checked Row 6 cell gives the bound at `37/84`. -/
theorem Cell.sound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hcaps : ShortCaps U S P) (h420 : ∀ᶠ n in U, 420 ∣ n)
    {g : Group} {c : Cell} (hg : groupOK g = true) (hc : c.ok g = true)
    (hlo : (g.lo.val : ℝ) ≤ a) (hhi : a ≤ (g.hi.val : ℝ))
    (hrows : ∀ r ∈ c.rows, r.1.Holds g c P a) : P (cutoff.val : ℝ) ≤ (bench.val : ℝ) :=
  Cell.soundAt hP hcaps h420 (by norm_num [cutoff_val]) (by norm_num [cutoff_val])
    (by norm_num [bench_val]) (by norm_num [cutoff_val, bench_val]) hg hc hlo hhi hrows

/-! ## Tilings -/

/-- A chain covering `[lo, hi]` holds every point of it in one of its intervals. -/
theorem chainCovers_mem {a : ℝ} : ∀ {lo hi : NQ} {l : List (NQ × NQ)},
    chainCovers lo hi l = true → (lo.val : ℝ) ≤ a → a ≤ hi.val →
      ∃ lh ∈ l, (lh.1.val : ℝ) ≤ a ∧ a ≤ lh.2.val
  | _, _, [], h, _, _ => by simp [chainCovers] at h
  | lo, hi, lh :: rest, h, hlo, hhi => by
    simp only [chainCovers, Bool.and_eq_true, Bool.or_eq_true, NQ.le_iff] at h
    obtain ⟨h₁, h₂⟩ := h
    have h₁' := (Rat.cast_le (K := ℝ)).mpr h₁
    rcases le_or_gt a lh.2.val with ha | ha
    · exact ⟨lh, List.mem_cons_self .., h₁'.trans hlo, ha⟩
    · rcases h₂ with h₂ | h₂
      · exact absurd (hhi.trans ((Rat.cast_le (K := ℝ)).mpr h₂)) (not_le.mpr ha)
      · obtain ⟨lh', hmem, h'⟩ := chainCovers_mem h₂ ha.le hhi
        exact ⟨lh', List.mem_cons_of_mem _ hmem, h'⟩

/-- **Soundness of a tiling.** A tiling of `[lo, hi]` in the branch `(tq, dq)` bounds
`P(s)` by `B` at every least scale in `[lo, hi]`, along targets divisible by `420` with
the pair caps at the actual periods below `1`, when the rows of its cells hold. -/
theorem Tiling.soundAt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} {s B : NQ}
    (hP : StandingProfile U S P a) (hcaps : ShortCaps U S P) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs : 1 < 4 * (s.val : ℝ)) (hs₁ : (s.val : ℝ) < 1) (hB4 : 4 * (B.val : ℝ) < 1)
    (hBs : 2 * (B.val : ℝ) < s.val)
    {lo hi : NQ} {tq dq : Option ℕ} {cells : List (Group × Cell)}
    (ht : TilingAt s B lo hi tq dq cells) (hlo : (lo.val : ℝ) ≤ a) (hhi : a ≤ (hi.val : ℝ))
    (hrows : ∀ (g : Group) (c : Cell), groupOKAt s B g = true → c.okAt s B g = true → c.tq = tq →
      c.dq = dq → (g.lo.val : ℝ) ≤ a → a ≤ (g.hi.val : ℝ) → ∀ r ∈ c.rows,
        r.1.HoldsAt (s.val : ℝ) g c P a) : P (s.val : ℝ) ≤ (B.val : ℝ) := by
  obtain ⟨lh, hmem, h₁, h₂⟩ := chainCovers_mem ht.2 hlo hhi
  obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨hg, hc, htq, hdq⟩ := ht.1 gc hgc
  exact Cell.soundAt hP hcaps h420 hs hs₁ hB4 hBs hg hc h₁ h₂ (hrows _ _ hg hc htq hdq h₁ h₂)

/-- A checked Row 6 tiling gives the bound at `37/84`. -/
theorem Tiling.sound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hcaps : ShortCaps U S P) (h420 : ∀ᶠ n in U, 420 ∣ n)
    {lo hi : NQ} {tq dq : Option ℕ} {cells : List (Group × Cell)}
    (ht : Tiling lo hi tq dq cells) (hlo : (lo.val : ℝ) ≤ a) (hhi : a ≤ (hi.val : ℝ))
    (hrows : ∀ (g : Group) (c : Cell), groupOK g = true → c.ok g = true → c.tq = tq →
      c.dq = dq → (g.lo.val : ℝ) ≤ a → a ≤ (g.hi.val : ℝ) → ∀ r ∈ c.rows, r.1.Holds g c P a) :
    P (cutoff.val : ℝ) ≤ (bench.val : ℝ) :=
  Tiling.soundAt hP hcaps h420 (by norm_num [cutoff_val]) (by norm_num [cutoff_val])
    (by norm_num [bench_val]) (by norm_num [cutoff_val, bench_val]) ht hlo hhi hrows

end Erdos361.Certificates.Row6Mid
