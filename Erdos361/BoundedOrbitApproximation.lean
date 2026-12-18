module

public import Erdos361.FiniteCircleSmoothing
public import Erdos361.GridScoreBounds
public import Erdos361.OrbitApproximation
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# A frequency bound for uniform orbit approximation

Away from the grid endpoints the label is locally constant. The points of
small order have disjoint neighborhoods, where we assign the label of the
center. Finite Fejér averaging then gives a probability vector of trigonometric
polynomials, with a uniform mean error bound on every cyclic orbit.
-/

public section

namespace Erdos361

open Finset Set Metric

private theorem circleArc_eq_ball (t r : ℝ) :
    circleArc (t - r) (t + r) = ball (t : UnitAddCircle) r := by
  ext x
  rw [mem_ball, dist_eq_norm]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [← QuotientAddGroup.mk_sub]
    exact (QuotientAddGroup.norm_mk_le_norm (m := u - t)).trans_lt
      (by rw [Real.norm_eq_abs, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  · intro hx
    obtain ⟨u, hu, hn, _⟩ := exists_circle_lift_norm (x - (t : UnitAddCircle))
    have hu' := abs_lt.mp (hn.trans_lt hx)
    exact ⟨t + u, ⟨by linarith [hu'.1], by linarith [hu'.2]⟩, by
      change ((t + u : ℝ) : UnitAddCircle) = x
      rw [QuotientAddGroup.mk_add, hu]; abel⟩

private theorem label_eq_of_near {B : Type*} (label : UnitAddCircle → B)
    (ts : Finset ℝ) (hfront : ∀ b, frontier {z | label z = b} ⊆
      (fun t : ℝ => (t : UnitAddCircle)) '' (ts : Set ℝ))
    {β : ℝ} (hβ : 0 < β) {x y : UnitAddCircle}
    (hx : x ∉ circleStrips ts β) (hxy : dist y x < β) : label y = label x := by
  let U := ball x β
  let C := {z | label z = label x}
  have hconn : IsPreconnected U := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    dsimp [U]
    rw [← circleArc_eq_ball]
    exact isPreconnected_Ioo.image _ (AddCircle.continuous_mk' 1).continuousOn
  have havoid (z : UnitAddCircle) (hz : z ∈ U) : z ∉ frontier C := by
    intro h
    obtain ⟨t, ht, rfl⟩ := hfront (label x) h
    apply hx
    refine Set.mem_iUnion₂.mpr ⟨t, ht, ?_⟩
    rw [circleArc_eq_ball, mem_ball, dist_comm]
    exact hz
  have hxu : x ∈ U := mem_ball_self hβ
  have hxC : x ∈ interior C := by
    by_contra h
    exact havoid x hxu ⟨subset_closure rfl, h⟩
  have hsub : U ⊆ interior C := by
    apply hconn.subset_of_closure_inter_subset isOpen_interior ⟨x, hxu, hxC⟩
    intro z hz
    by_contra h
    exact havoid z hz.2 ⟨closure_mono interior_subset hz.1, h⟩
  have hyC : y ∈ C := interior_subset (hsub hxy)
  exact hyC

private def SmallOrder (S : ℕ) (x : UnitAddCircle) : Prop :=
  ∃ q : ℕ, 0 < q ∧ q ≤ S ∧ q • x = 0

private theorem separated_smallOrder {S : ℕ} {x y : UnitAddCircle}
    (hx : SmallOrder S x) (hy : SmallOrder S y) (hne : x ≠ y) :
    1 ≤ ((S : ℝ) + 1) ^ 2 * dist x y := by
  obtain ⟨q, hq, hqS, hx⟩ := hx
  obtain ⟨r, hr, hrS, hy⟩ := hy
  have hqx : (q * r) • x = 0 := by rw [mul_nsmul, hx, smul_zero]
  have hry : (q * r) • y = 0 := by rw [Nat.mul_comm q r, mul_nsmul, hy, smul_zero]
  have hann : (q * r) • (x - y) = 0 := by rw [nsmul_sub, hqx, hry, sub_zero]
  have hadd : addOrderOf (x - y) ∣ q * r := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hann
  have hfin : IsOfFinAddOrder (x - y) := by
    exact addOrderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos hadd (Nat.mul_pos hq hr))
  have hlo := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hfin (sub_ne_zero.mpr hne)
  have hle : (addOrderOf (x-y) : ℝ) ≤ ((S : ℝ) + 1) ^ 2 := by
    have hqr := (Nat.le_of_dvd (Nat.mul_pos hq hr) hadd).trans (Nat.mul_le_mul hqS hrS)
    exact (show (addOrderOf (x-y) : ℝ) ≤ (S : ℝ) * S by exact_mod_cast hqr).trans
      (by nlinarith [Nat.cast_nonneg (α := ℝ) S])
  rw [nsmul_eq_mul] at hlo
  rw [dist_eq_norm]
  exact hlo.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

private theorem smallOrder_grid (S q : ℕ) [NeZero q] (hq : q ≤ S) (j : ZMod q) :
    SmallOrder S (ZMod.toAddCircle j) := by
  refine ⟨q, NeZero.pos q, hq, ?_⟩
  rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]

private theorem orbit_error_bound (ts : Finset ℝ) (S : ℕ) (e : UnitAddCircle → ℝ)
    (hunit : ∀ x, e x ≤ 1)
    (hgood : ∀ x, x ∉ circleStrips ts (1 / ((S : ℝ) + 1)) ∨ SmallOrder S x →
      e x ≤ 1 / ((S : ℝ) + 1))
    (q : ℕ) [NeZero q] :
    (q : ℝ)⁻¹ * ∑ j : ZMod q, e (ZMod.toAddCircle j) ≤
      (3 * (ts.card : ℝ) + 1) / ((S : ℝ) + 1) := by
  classical
  let β : ℝ := 1 / ((S : ℝ) + 1)
  have hβ : 0 < β := by positivity
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  by_cases hqS : q ≤ S
  · have hsum : ∑ j : ZMod q, e (ZMod.toAddCircle j) ≤ (q : ℝ) * β := by
      simpa only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] using
        (Finset.sum_le_sum (fun (j : ZMod q) (_ : j ∈ Finset.univ) =>
          hgood _ (Or.inr (smallOrder_grid S q hqS j))))
    calc
      _ ≤ (q : ℝ)⁻¹ * ((q : ℝ) * β) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = β := by rw [← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]
      _ ≤ _ := by
        dsimp [β]
        rw [div_le_div_iff_of_pos_right (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) ts.card]
  · let B := ts.biUnion (fun t => gridWindow q (t - β) (t + β))
    have hsmall : 1 / (q : ℝ) ≤ β := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (show S + 1 ≤ q by omega)
    have hB : (B.card : ℝ) / q ≤ (ts.card : ℝ) * (3 * β) :=
      (gridBoundary_mass_le (NeZero.pos q) ts hβ.le).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have heach (j : ℕ) (hj : j ∈ Finset.range q) :
        e (((j : ℝ) / q : ℝ) : UnitAddCircle) ≤ β + if j ∈ B then 1 else 0 := by
      split_ifs with hjB
      · linarith [hunit (((j : ℝ) / q : ℝ) : UnitAddCircle)]
      rw [add_zero]
      exact hgood _ (Or.inl (fun h => hjB (mem_gridBoundary_of_mem_circleStrips (mem_range.mp hj) h)))
    rw [sum_circle_grid, ← div_eq_inv_mul]
    apply (div_le_iff₀ hq).mpr
    have hind : (∑ j ∈ Finset.range q, (if j ∈ B then (1 : ℝ) else 0)) ≤ B.card := by
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_le_card (show (Finset.range q).filter (· ∈ B) ⊆ B from
        fun j hj => (Finset.mem_filter.mp hj).2)
    calc
      _ ≤ ∑ j ∈ Finset.range q, (β + if j ∈ B then (1 : ℝ) else 0) := sum_le_sum heach
      _ ≤ q * β + B.card := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact add_le_add_right hind _
      _ ≤ _ := by
        have h := (div_le_iff₀ hq).mp hB
        rw [div_eq_mul_inv, ← one_div, show 1 / ((S : ℝ) + 1) = β from rfl]
        linarith

private theorem indicator_error_le_one (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    |a - b| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

/-- Bounded trigonometric weights approximate the fibers of a finite circle
labeling on every finite cyclic grid. The same weights have total mass one at
every circle point. -/
theorem exists_bounded_orbit_label_weights {B : Type*} [Fintype B]
    (label : UnitAddCircle → B) (ts : Finset ℝ)
    (hfront : ∀ b, frontier {z | label z = b} ⊆
      (fun t : ℝ => (t : UnitAddCircle)) '' (ts : Set ℝ)) (S : ℕ) :
    ∃ w : B → UnitAddCircle → ℝ, ∃ c : B → ℤ →₀ ℂ,
      (∀ b k, k ∈ (c b).support → k.natAbs ≤ gridSmoothingDegree S) ∧
      (∀ b x, (w b x : ℂ) = ∑ k ∈ (c b).support, c b k * fourier k x) ∧
      (∀ b x, w b x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, ∑ b, w b x = 1) ∧
      ∀ (q : ℕ) [NeZero q] (b : B), (q : ℝ)⁻¹ * ∑ j : ZMod q,
        |w b (ZMod.toAddCircle j) - ({z | label z = b} : Set UnitAddCircle).indicator
          (fun _ => (1 : ℝ)) (ZMod.toAddCircle j)| ≤ (3 * (ts.card : ℝ) + 1) / ((S : ℝ) + 1) := by
  classical
  let β : ℝ := 1 / ((S : ℝ) + 1)
  let τ : ℝ := 1 / (4 * ((S : ℝ) + 1) ^ 2)
  have hβ : 0 < β := by positivity
  have hτ : 0 < τ := by positivity
  have hτβ : 2 * τ ≤ β := by
    dsimp [τ, β]
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) S, sq_nonneg (S : ℝ)]
  let Good (x : UnitAddCircle) := x ∉ circleStrips ts β ∨ SmallOrder S x
  have hcompatible {x y : UnitAddCircle} (hx : Good x) (hy : Good y)
      (hd : dist x y < 2 * τ) : label x = label y := by
    rcases hx with hx | hx
    · exact (label_eq_of_near label ts hfront hβ hx (by rw [dist_comm]; exact hd.trans_le hτβ)).symm
    rcases hy with hy | hy
    · exact label_eq_of_near label ts hfront hβ hy (hd.trans_le hτβ)
    by_contra hne
    have hlo := separated_smallOrder hx hy (fun h => hne (congrArg label h))
    have hhalf : ((S : ℝ) + 1) ^ 2 * (2 * τ) = 1 / 2 := by
      dsimp [τ]
      field_simp
      ring
    have hhi := mul_lt_mul_of_pos_left hd (show 0 < ((S : ℝ) + 1) ^ 2 by positivity)
    linarith
  let relabel (y : UnitAddCircle) :=
    if h : ∃ x, Good x ∧ dist x y < τ then label h.choose else label y
  have hclose {x y : UnitAddCircle} (hx : Good x) (hd : dist x y < τ) : relabel y = label x := by
    have hex : ∃ z, Good z ∧ dist z y < τ := ⟨x, hx, hd⟩
    rw [show relabel y = label hex.choose from dite_eq_left hex]
    obtain ⟨hg, hn⟩ := hex.choose_spec
    apply hcompatible hg hx
    have h := dist_triangle_right hex.choose x y
    linarith
  let m := gridSmoothingDegree S
  let : NeZero m := ⟨by dsimp [m, gridSmoothingDegree]; positivity⟩
  let a (b : B) (j : ZMod m) : ℝ := if relabel (ZMod.toAddCircle j) = b then 1 else 0
  let v (b : B) (x : UnitAddCircle) : ℝ := if label x = b then 1 else 0
  let w (b : B) (x : UnitAddCircle) := ∑ j : ZMod m, fejerWeight m x j * a b j
  have ha (b : B) (j : ZMod m) : a b j ∈ Icc (0 : ℝ) 1 := by
    dsimp [a]; split <;> simp
  have hv (b : B) (x : UnitAddCircle) : v b x ∈ Icc (0 : ℝ) 1 := by
    dsimp [v]; split <;> simp
  choose c hsupport heval using fun b => exists_fejer_expansion m (a b)
  have hw (b : B) (x : UnitAddCircle) : w b x ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact sum_nonneg fun j _ => mul_nonneg (fejerWeight_nonneg m x j) (ha b j).1
    · rw [← sum_fejerWeight m x]
      exact sum_le_sum fun j _ => mul_le_of_le_one_right (fejerWeight_nonneg m x j) (ha b j).2
  refine ⟨w, c, hsupport, heval, hw, ?_, ?_⟩
  · intro x
    calc
      _ = ∑ j : ZMod m, fejerWeight m x j * ∑ b, a b j := by
        simp_rw [w, mul_sum]
        rw [sum_comm]
      _ = 1 := by simp [a, sum_fejerWeight]
  · intro q _ b
    change (q : ℝ)⁻¹ * ∑ j : ZMod q, |w b (ZMod.toAddCircle j) -
      ({z | label z = b} : Set UnitAddCircle).indicator (fun _ => (1 : ℝ)) (ZMod.toAddCircle j)| ≤ _
    simp only [Set.indicator, Set.mem_ofPred_eq]
    change (q : ℝ)⁻¹ * ∑ j : ZMod q, |w b (ZMod.toAddCircle j) - v b (ZMod.toAddCircle j)| ≤ _
    apply orbit_error_bound ts S _ (fun x => indicator_error_le_one _ _ (hw b x) (hv b x)) _ q
    intro x hx
    have hsum : w b x - v b x = ∑ j : ZMod m, fejerWeight m x j * (a b j - v b x) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_fejerWeight, one_mul, w]
    have hterm (j : ZMod m) : |fejerWeight m x j * (a b j - v b x)| ≤ τ⁻¹ ^ 2 / (m : ℝ) ^ 2 := by
      by_cases hj : dist x (ZMod.toAddCircle j) < τ
      · have he : a b j = v b x := by simp only [a, v, hclose hx hj]
        rw [he, sub_self, mul_zero, abs_zero]
        positivity
      · rw [abs_mul, abs_of_nonneg (fejerWeight_nonneg m x j)]
        exact (mul_le_of_le_one_right (fejerWeight_nonneg m x j)
          (indicator_error_le_one _ _ (ha b j) (hv b x))).trans
            (fejerWeight_le_of_dist m x j hτ (le_of_not_gt hj))
    rw [hsum]
    calc
      _ ≤ ∑ j : ZMod m, |fejerWeight m x j * (a b j - v b x)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : ZMod m, τ⁻¹ ^ 2 / (m : ℝ) ^ 2 := sum_le_sum fun j _ => hterm j
      _ = _ := by
        simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
        dsimp [m, gridSmoothingDegree, τ]
        push_cast
        field_simp
        ring

end Erdos361
