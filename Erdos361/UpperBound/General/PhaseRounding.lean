module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real

/-! # Phase rounding

The fractional-part formula for the rounding correction is continuous across integer phases on
the required range of densities. -/

@[expose] public section

open Set

namespace Erdos361

/-- The terminal rounding correction for phase density `q` and offset `θ`. -/
noncomputable def phaseRounding (q θ : ℝ) : ℝ :=
  q - q ^ 2 / 2 - θ / 2 * max 0 (q - θ / 2)

/-- The scalar correction is jointly continuous in its two arguments. -/
theorem continuous_phaseRounding : Continuous (fun p : ℝ × ℝ => phaseRounding p.1 p.2) := by
  unfold phaseRounding
  exact (continuous_fst.sub ((continuous_fst.pow 2).div_const 2)).sub
    ((continuous_snd.div_const 2).mul (continuous_const.max
      (continuous_fst.sub (continuous_snd.div_const 2))))

/-- Increasing the density increases the correction by at most the density increment. -/
theorem phaseRounding_sub_bounds {q r θ : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r)
    (hr : r ≤ 1 / 2) (hθ : θ ∈ Icc 0 1) :
    0 ≤ phaseRounding r θ - phaseRounding q θ ∧
      phaseRounding r θ - phaseRounding q θ ≤ r - q := by
  let d := max 0 (r - θ / 2) - max 0 (q - θ / 2)
  have hd₀ : 0 ≤ d := sub_nonneg.mpr (max_le_max le_rfl (sub_le_sub_right hqr _))
  have hd : d ≤ r - q := by
    dsimp only [d]
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left (0 : ℝ) (q - θ / 2)])
      (by linarith [le_max_right (0 : ℝ) (q - θ / 2)])
  have hθ₂ : 0 ≤ θ / 2 := by linarith [hθ.1]
  have hdiff : 0 ≤ r - q := sub_nonneg.mpr hqr
  have hfactor : 0 ≤ 1 - (r + q) / 2 - θ / 2 := by linarith [hθ.2]
  have hsum : 0 ≤ (r + q) / 2 := by linarith
  rw [show phaseRounding r θ - phaseRounding q θ =
      (r - q) * (1 - (r + q) / 2) - θ / 2 * d by unfold phaseRounding d; ring]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hd hθ₂, mul_nonneg hdiff hfactor]
  · nlinarith only [mul_nonneg hθ₂ hd₀, mul_nonneg hdiff hsum]

/-- The correction is nondecreasing in the density on `[0, 1/2]`. -/
theorem monotoneOn_phaseRounding {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    MonotoneOn (fun q => phaseRounding q θ) (Icc 0 (1 / 2)) := by
  intro q hq r hr hqr
  exact sub_nonneg.mp (phaseRounding_sub_bounds hq.1 hqr hr.2 hθ).1

/-- The correction is 1-Lipschitz in the density on `[0, 1/2]`. -/
theorem lipschitzOnWith_phaseRounding {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    LipschitzOnWith 1 (fun q => phaseRounding q θ) (Icc 0 (1 / 2)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro q hq r hr
  have ordered (x y : ℝ) (hx : x ∈ Icc 0 (1 / 2)) (hy : y ∈ Icc 0 (1 / 2))
      (hxy : x ≤ y) : dist (phaseRounding y θ) (phaseRounding x θ) ≤ dist y x := by
    obtain ⟨h₀, h₁⟩ := phaseRounding_sub_bounds hx.1 hxy hy.2 hθ
    simpa only [Real.dist_eq, abs_of_nonneg h₀, abs_of_nonneg (sub_nonneg.mpr hxy)] using h₁
  rw [NNReal.coe_one, one_mul]
  rcases le_total q r with hqr | hrq
  · rw [dist_comm (phaseRounding q θ), dist_comm q]
    exact ordered q r hq hr hqr
  · exact ordered r q hr hq hrq

/-- The correction is nonnegative and at most `3/8` on the phase rectangle. -/
theorem phaseRounding_mem_Icc {q θ : ℝ} (hq : q ∈ Icc 0 (1 / 2)) (hθ : θ ∈ Icc 0 1) :
    phaseRounding q θ ∈ Icc 0 (3 / 8) := by
  refine ⟨?_, ?_⟩
  · have hzero : (0 : ℝ) ∈ Icc 0 (1 / 2) := ⟨le_rfl, by norm_num⟩
    have hphase : phaseRounding 0 θ = 0 := by
      unfold phaseRounding
      rw [max_eq_left (show 0 - θ / 2 ≤ 0 by linarith [hθ.1])]
      ring
    have h := monotoneOn_phaseRounding hθ hzero hq hq.1
    simpa only [hphase] using h
  · have hnonneg : 0 ≤ θ / 2 * max 0 (q - θ / 2) :=
      mul_nonneg (by linarith [hθ.1]) (le_max_left _ _)
    unfold phaseRounding
    nlinarith only [hnonneg, sq_nonneg (q - 1 / 2), hq.2]

/-- Once the offset reaches twice the density, the phase term is constant. -/
theorem phaseRounding_eq_of_two_mul_le {q θ : ℝ} (h : 2 * q ≤ θ) :
    phaseRounding q θ = q - q ^ 2 / 2 := by
  simp [phaseRounding, max_eq_left (show q - θ / 2 ≤ 0 by linarith)]

/-- The correction takes the same value at both ends of a period. -/
theorem phaseRounding_endpoints {q : ℝ} (hq : q ≤ 1 / 2) :
    phaseRounding q 0 = phaseRounding q 1 := by
  rw [phaseRounding_eq_of_two_mul_le (show 2 * q ≤ 1 by linarith)]
  simp [phaseRounding]

/-- The correction is convex in the offset up to twice the density. -/
theorem convexOn_phaseRounding (q : ℝ) :
    ConvexOn ℝ (Icc 0 (2 * q)) (phaseRounding q) := by
  have hsq : ConvexOn ℝ univ (fun θ : ℝ => θ ^ 2) :=
    (show Even (2 : ℕ) from ⟨1, by norm_num⟩).convexOn_pow
  have hshift : ConvexOn ℝ (Icc 0 (2 * q)) (fun θ : ℝ => (θ - q) ^ 2) := by
    simpa only [sub_eq_add_neg, Function.comp_def, preimage_univ] using
      (hsq.translate_left (-q)).subset (subset_univ (Icc 0 (2 * q))) (convex_Icc _ _)
  refine ((hshift.smul (show (0 : ℝ) ≤ 1 / 4 by norm_num)).add_const (q - 3 * q ^ 2 / 4)).congr ?_
  intro θ hθ
  have h : 0 ≤ q - θ / 2 := by linarith [hθ.2]
  change 1 / 4 * (θ - q) ^ 2 + (q - 3 * q ^ 2 / 4) = phaseRounding q θ
  rw [phaseRounding, max_eq_right h]
  ring

/-- The correction evaluated on a fractional part has period one. -/
theorem periodic_phaseRounding_fract (q : ℝ) :
    Function.Periodic (fun t : ℝ => phaseRounding q (Int.fract t)) 1 := by
  intro t
  exact congrArg (phaseRounding q) (Int.fract_periodic ℝ t)

/-- Joint continuity of the periodic correction on the density range used by rounding. -/
theorem continuousOn_phaseRounding_fract :
    ContinuousOn (fun p : ℝ × ℝ => phaseRounding p.1 (Int.fract p.2))
      (Icc 0 (1 / 2) ×ˢ (univ : Set ℝ)) := by
  have hc : Continuous (fun p : (ℝ × ℝ) × ℝ => phaseRounding (min p.1.1 (1 / 2)) p.2) :=
    continuous_phaseRounding.comp
      (((continuous_fst.comp continuous_fst).min continuous_const).prodMk continuous_snd)
  have hw := hc.continuousOn.comp_fract continuous_snd
    (fun p : ℝ × ℝ => phaseRounding_endpoints (min_le_right p.1 (1 / 2)))
  apply hw.continuousOn.congr
  intro p hp
  exact congrArg (fun q => phaseRounding q (Int.fract p.2)) (min_eq_left hp.1.2).symm

end Erdos361
