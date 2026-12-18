module

public import Erdos361.DisjointOrbitApproximation
public import Erdos361.MaskStatisticsError
public import Erdos361.MaskStatisticsExpansion
public import Erdos361.MaskStatisticsRectangles
import Mathlib.Tactic.Linarith

/-!
# Uniform approximation of masks on cyclic phase orbits

Each coordinate is labeled by a finite partition of the circle. Finite
boundaries permit a common trigonometric approximation for all orbit orders.
Disjointizing the coordinate weights keeps every union of product cells
between zero and one, including at phases outside the sampled orbit.
-/

@[expose] public section

namespace Erdos361

open Finset
open scoped BigOperators

private theorem exists_label_weights {B : Type*} [Fintype B] (label : UnitAddCircle → B)
    (hboundary : ∀ b, (frontier {z | label z = b}).Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : B → UnitAddCircle → ℝ, ∃ c : B → ℤ →₀ ℂ,
      (∀ b z, (w b z : ℂ) = ∑ k ∈ (c b).support, c b k * fourier k z) ∧
      (∀ b z, w b z ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ z, ∑ b, w b z ≤ 1) ∧
      ∀ (n : ℕ) [NeZero n] (r : ZMod n) (b : B),
        (n : ℝ)⁻¹ * ∑ x : ZMod n, |w b (ZMod.toAddCircle (r * x)) -
          ({z | label z = b} : Set UnitAddCircle).indicator (fun _ => (1 : ℝ))
            (ZMod.toAddCircle (r * x))| ≤ ε := by
  classical
  let : LinearOrder B := LinearOrder.lift' (Fintype.equivFin B) (Fintype.equivFin B).injective
  let arc (b : B) := {z | label z = b}
  have hdisj (i j : B) (hij : i ≠ j) : Disjoint (arc i) (arc j) := by
    apply Set.disjoint_left.mpr
    intro z hi hj
    exact hij (hi.symm.trans hj)
  obtain ⟨w, c, heval, hw, htotal, herr⟩ :=
    exists_disjoint_orbit_polynomials arc hboundary hdisj hε
  refine ⟨w, c, heval, hw, htotal, ?_⟩
  intro n _ r b
  let q := addOrderOf r
  let : NeZero q := ⟨(addOrderOf_pos r).ne'⟩
  let error (z : UnitAddCircle) := |w b z - (arc b).indicator (fun _ => (1 : ℝ)) z|
  have hphase := mean_phase_eq_mean_grid r (q := q) rfl error
  simp only [Fintype.expect_eq_sum_div_card, ZMod.card, div_eq_inv_mul] at hphase
  change (n : ℝ)⁻¹ * (∑ x : ZMod n, error (ZMod.toAddCircle (r*x))) ≤ ε
  rw [hphase]
  exact herr q b

variable {ι : Type*} [Fintype ι] {B : ι → Type*} [∀ i, Fintype (B i)]

/-- Indicator of the selected product cells in phase space. -/
noncomputable def phaseMaskIndicator (label : (i : ι) → UnitAddCircle → B i)
    (mask : Finset ((i : ι) → B i)) (z : ι → UnitAddCircle) : ℝ := by
  classical
  exact if (fun i => label i (z i)) ∈ mask then 1 else 0

omit [∀ i, Fintype (B i)] in
private theorem indicator_as_maskWeight [∀ i, DecidableEq (B i)] (label : (i : ι) → UnitAddCircle → B i)
    (mask : Finset ((i : ι) → B i)) (z : ι → UnitAddCircle) :
    phaseMaskIndicator label mask z = maskWeight mask
      (fun i j => if label i (z i) = j then 1 else 0) := by
  classical
  rw [maskWeight_indicator mask (fun i j => label i (z i) = j)
    (fun _ _ _ hj hk => hj.symm.trans hk)]
  unfold phaseMaskIndicator
  congr 1
  exact propext ⟨fun hm => ⟨_, hm, fun _ => rfl⟩, fun ⟨c, hc, he⟩ => (funext he).symm ▸ hc⟩

/-- Multiply the coordinate polynomials of each product cell and sum over the
selected cells. -/
noncomputable def maskPolynomial (mask : Finset ((i : ι) → B i))
    (coeff : (i : ι) → B i → ℤ →₀ ℂ) : AddMonoidAlgebra ℂ (ι → ℤ) :=
  ∑ cell ∈ mask, ∏ i, coordinatePolynomial i (coeff i (cell i))

omit [∀ i, Fintype (B i)] in
/-- Multiplying across disjoint coordinates preserves the individual frequency
bounds. -/
theorem natAbs_le_of_mem_maskPolynomial_support
    (mask : Finset ((i : ι) → B i)) (coeff : (i : ι) → B i → ℤ →₀ ℂ) {m : ℕ}
    (hcoeff : ∀ i b k, k ∈ (coeff i b).support → k.natAbs ≤ m)
    {t : ι → ℤ} (ht : t ∈ (maskPolynomial mask coeff).coeff.support) (i : ι) :
    (t i).natAbs ≤ m := by
  classical
  have hprod (cell : (i : ι) → B i) :
      (∏ j, coordinatePolynomial j (coeff j (cell j))) =
      ∑ k : (j : ι) → ↥(coeff j (cell j)).support,
        AddMonoidAlgebra.single (fun j => (k j).val) (∏ j, coeff j (cell j) (k j).val) := by
    have hc (j : ι) : coordinatePolynomial j (coeff j (cell j)) =
        ∑ k : ↥(coeff j (cell j)).support,
          AddMonoidAlgebra.single (Pi.single j k.val) (coeff j (cell j) k.val) := by
      unfold coordinatePolynomial
      exact (Finset.sum_attach _ _).symm
    simp_rw [hc]
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro k _
    rw [AddMonoidAlgebra.prod_single]
    congr 1
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro l _ hlj
      exact Pi.single_eq_of_ne hlj.symm _
    · simp
  by_contra! hlarge
  apply (Finsupp.mem_support_iff.mp ht)
  simp only [maskPolynomial, hprod, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine sum_eq_zero fun cell _ => sum_eq_zero fun k _ => ?_
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
  intro heq
  have hi := congrFun heq i
  have hk := hcoeff i (cell i) (k i).val (k i).property
  omega

/-- Coordinate weights with uniform orbit error give a polynomial for every
union of product cells. -/
theorem mask_polynomials_of_weights {α : Type*} [DecidableEq ι] (label : (i : ι) → UnitAddCircle → B i)
    (mask : α → Finset ((i : ι) → B i)) (weight : (i : ι) → B i → UnitAddCircle → ℝ)
    (coeff : (i : ι) → B i → ℤ →₀ ℂ)
    (heval : ∀ i b z, (weight i b z : ℂ) = ∑ k ∈ (coeff i b).support, coeff i b k * fourier k z)
    (hw : ∀ i b z, weight i b z ∈ Set.Icc 0 1) (htotal : ∀ i z, ∑ b, weight i b z ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (herr : ∀ i (n : ℕ) [NeZero n] (r : ZMod n) b,
      (n : ℝ)⁻¹ * ∑ x : ZMod n, |weight i b (ZMod.toAddCircle (r * x)) -
        ({z | label i z = b} : Set UnitAddCircle).indicator (fun _ => (1 : ℝ))
          (ZMod.toAddCircle (r * x))| ≤ δ) :
    ∃ w : α → (ι → UnitAddCircle) → ℝ,
      (∀ a z, torusEval z (maskPolynomial (mask a) coeff) = (w a z : ℂ)) ∧
      (∀ a z, w a z ∈ Set.Icc 0 1) ∧
      ∀ a (n : ℕ) [NeZero n] (η : ι → ZMod n),
        (n : ℝ)⁻¹ * ∑ x : ZMod n,
          |w a (fun i => ZMod.toAddCircle (η i * x)) -
            phaseMaskIndicator label (mask a) (fun i => ZMod.toAddCircle (η i * x))| ≤
            (Fintype.card ((i : ι) → B i) : ℝ) * Fintype.card ι * δ := by
  classical
  let w (a : α) (z : ι → UnitAddCircle) := maskWeight (mask a) (fun i b => weight i b (z i))
  refine ⟨w, ?_, ?_, ?_⟩
  · intro a z
    simp only [maskPolynomial, w, maskWeight, map_sum, map_prod, torusEval_coordinatePolynomial,
      Complex.ofReal_sum, Complex.ofReal_prod, heval]
  · intro a z
    exact maskWeight_mem_unitInterval (mask a) _ (fun i b => (hw i b (z i)).1)
      (fun i => htotal i (z i))
  · intro a n _ η
    let z (x : ZMod n) (i : ι) := ZMod.toAddCircle (η i * x)
    have h := maskWeight_mean_error (mask a)
      (fun x i b => weight i b (z x i)) (fun x i b => if label i (z x i) = b then 1 else 0)
      (fun _ _ => δ) (fun x i b => hw i b (z x i))
      (fun _ _ _ => by split <;> simp) (fun i b => by simpa [ZMod.card, z, Set.indicator] using herr i n (η i) b)
    rw [ZMod.card] at h
    change (n : ℝ)⁻¹ * ∑ x : ZMod n, |w a (z x) - phaseMaskIndicator label (mask a) (z x)| ≤ _
    simp_rw [indicator_as_maskWeight]
    refine h.trans ?_
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (mask a).card_le_univ) (Nat.cast_nonneg _)) hδ

/-- Uniform approximation of every selected mask, simultaneously for all
moduli and all choices of phase frequencies, including frequency zero. -/
theorem exists_mask_polynomials {α : Type*} (label : (i : ι) → UnitAddCircle → B i)
    (hboundary : ∀ i b, (frontier {z | label i z = b}).Finite)
    (mask : α → Finset ((i : ι) → B i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : α → AddMonoidAlgebra ℂ (ι → ℤ), ∃ w : α → (ι → UnitAddCircle) → ℝ,
      (∀ a z, torusEval z (p a) = (w a z : ℂ)) ∧
      (∀ a z, w a z ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ a (n : ℕ) [NeZero n] (η : ι → ZMod n),
        (n : ℝ)⁻¹ * ∑ x : ZMod n,
          |w a (fun i => ZMod.toAddCircle (η i * x)) -
            phaseMaskIndicator label (mask a) (fun i => ZMod.toAddCircle (η i * x))| ≤ ε := by
  classical
  let cap : ℝ := (Fintype.card ((i : ι) → B i) : ℝ) * Fintype.card ι
  have hcap : 0 ≤ cap := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let δ := ε / (cap + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  choose weight coeff heval hw htotal herr using fun i => exists_label_weights (label i) (hboundary i) hδ
  obtain ⟨w, hval, hb, herr⟩ :=
    mask_polynomials_of_weights label mask weight coeff heval hw htotal hδ.le herr
  refine ⟨fun a => maskPolynomial (mask a) coeff, w, hval, hb, fun a n _ η => (herr a n η).trans ?_⟩
  calc
    cap * δ ≤ (cap + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    _ = ε := by dsimp [δ]; field_simp

end Erdos361
