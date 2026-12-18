module

public import Erdos361.UpperBound.FullStatementBridge
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # Subsequential limits of the normalized maximum -/

@[expose] public section

open Filter Topology

namespace Erdos361

/-- If `LeadingTerm` holds, the subsequential limits of `f_c(n) / n` are exactly the
values of `L_c`. Every value is realized along a progression of the construction period. -/
theorem subsequentialLimits_eq_range_leadingCoefficient (h : LeadingTerm) {c : ℝ}
    (hc : 0 < c) :
    {x : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => (maximumSizeReal c (φ k) : ℝ) / φ k) atTop (𝓝 x)} =
      Set.range (leadingCoefficient c) := by
  have herr : Tendsto (fun n : ℕ => (maximumSizeReal c n : ℝ) / n - leadingCoefficient c n)
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨N, _, hN⟩ := h c (ε / 2) hc (half_pos hε)
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    simpa only [Real.dist_eq, sub_zero] using (hN n hn).trans_lt (half_lt_self_iff.mpr hε)
  ext x
  constructor
  · rintro ⟨φ, hφ, hlim⟩
    have hcoef : Tendsto (fun k => leadingCoefficient c (φ k)) atTop (𝓝 x) := by
      simpa only [Function.comp_apply, sub_sub_cancel, sub_zero] using
        hlim.sub (herr.comp hφ.tendsto_atTop)
    exact (leadingCoefficient_finite_range hc).isClosed.mem_of_tendsto hcoef
      (Eventually.of_forall fun k => ⟨φ k, rfl⟩)
  · rintro ⟨m, rfl⟩
    let Q := constructionPeriod (min c (1 - c))
    have hQ : 0 < Q := constructionPeriod_pos _
    have hgcd (n : ℕ) : leadingCoefficient c (n.gcd Q) = leadingCoefficient c n :=
      leadingCoefficient_gcd hc n
    have hperiod (k : ℕ) : leadingCoefficient c (m + k * Q) = leadingCoefficient c m := by
      rw [← hgcd (m + k * Q), Nat.gcd_add_mul_right_left, hgcd]
    have hmono : StrictMono (fun k : ℕ => m + k * Q) := fun _ _ hkl =>
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hkl hQ) m
    have hcoef : Tendsto (fun k : ℕ => leadingCoefficient c (m + k * Q)) atTop
        (𝓝 (leadingCoefficient c m)) := by
      simpa only [hperiod] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => leadingCoefficient c m) atTop
          (𝓝 (leadingCoefficient c m)))
    refine ⟨fun k => m + k * Q, hmono, ?_⟩
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
      (herr.comp hmono.tendsto_atTop).add hcoef

end Erdos361
