module

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.Linarith

public section

open Set

namespace Erdos361

/-- A continuous cutoff with values in the unit interval can be uniformly
approximated by a real-valued trigonometric polynomial in the same interval. -/
theorem exists_bounded_trig_approximation (f : C(UnitAddCircle, ℝ))
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : C(UnitAddCircle, ℝ), ∃ coeff : ℤ →₀ ℂ,
      (∀ x, (p x : ℂ) = ∑ k ∈ coeff.support, coeff k * fourier k x) ∧
      (∀ x, p x ∈ Icc (0 : ℝ) 1) ∧ ∀ x, |p x - f x| < ε := by
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hden : 0 < 1 + 2 * δ := by linarith
  let fc : C(UnitAddCircle, ℂ) := ⟨fun x => ↑(f x), Complex.continuous_ofReal.comp f.continuous⟩
  have hclosure : fc ∈ closure (fourierSubalgebra (T := 1) : Set C(UnitAddCircle, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, fourierSubalgebra_closure_eq_top]
    trivial
  obtain ⟨g, hg, hgdist⟩ := Metric.mem_closure_iff.mp hclosure δ hδ
  have herr (x : UnitAddCircle) : |f x - (g x).re| < δ := by
    have h := (ContinuousMap.dist_apply_le_dist (f := fc) (g := g) x).trans_lt hgdist
    rw [Complex.dist_eq] at h
    simpa [fc] using (Complex.abs_re_le_norm (fc x - g x)).trans_lt h
  let p : C(UnitAddCircle, ℝ) := ⟨fun x => ((g x).re + δ) / (1 + 2 * δ), by fun_prop⟩
  let q : C(UnitAddCircle, ℂ) :=
    (((1 + 2 * δ)⁻¹ : ℝ) : ℂ) • (((2 : ℂ)⁻¹) • (g + star g) + (δ : ℂ) • 1)
  have hq : q ∈ fourierSubalgebra (T := 1) := by
    exact fourierSubalgebra.smul_mem (fourierSubalgebra.add_mem
      (fourierSubalgebra.smul_mem (fourierSubalgebra.add_mem hg (fourierSubalgebra.star_mem' hg)) _)
      (fourierSubalgebra.smul_mem fourierSubalgebra.one_mem _)) _
  have hqspan : q ∈ Submodule.span ℂ (range (fourier (T := 1))) := by
    rw [← fourierSubalgebra_coe]; exact hq
  obtain ⟨coeff, hcoeff⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hqspan
  refine ⟨p, coeff, ?_, ?_, ?_⟩
  · intro x
    have hpq : (p x : ℂ) = q x := by
      change ((((g x).re + δ) / (1 + 2 * δ) : ℝ) : ℂ) = _
      simp only [q, ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.star_apply,
        ContinuousMap.one_apply, smul_eq_mul, mul_one,
        show ∀ z : ℂ, z + star z = ↑(2 * z.re) from Complex.add_conj]
      push_cast
      ring
    rw [hpq, ← hcoeff]
    simp [Finsupp.sum]
  · intro x
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (herr x)
    change 0 ≤ ((g x).re + δ) / (1 + 2 * δ) ∧ ((g x).re + δ) / (1 + 2 * δ) ≤ 1
    constructor
    · exact div_nonneg (by linarith [(hf x).1]) hden.le
    · apply (div_le_iff₀ hden).mpr
      linarith [(hf x).2]
  · intro x
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (herr x)
    change |((g x).re + δ) / (1 + 2 * δ) - f x| < ε
    apply abs_lt.mpr
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hden]
      have htop := (hf x).2
      have hε' : ε = 4 * δ := by dsimp [δ]; ring
      rw [hε']
      nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr htop), sq_nonneg δ]
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hden]
      have hε' : ε = 4 * δ := by dsimp [δ]; ring
      rw [hε']
      nlinarith [mul_nonneg hδ.le (hf x).1, sq_nonneg δ]

/-- Disjoint closed sets admit a finite trigonometric polynomial that is
uniformly close to zero on the first and one on the second. -/
theorem exists_separating_trig_polynomial (zeroSet oneSet : Set UnitAddCircle)
    (hzero : IsClosed zeroSet) (hone : IsClosed oneSet) (hd : Disjoint zeroSet oneSet)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : C(UnitAddCircle, ℝ), ∃ coeff : ℤ →₀ ℂ,
      (∀ x, (p x : ℂ) = ∑ k ∈ coeff.support, coeff k * fourier k x) ∧
      (∀ x, p x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ zeroSet, |p x| < ε) ∧ ∀ x ∈ oneSet, |p x - 1| < ε := by
  obtain ⟨f, hf0, hf1, hf⟩ := exists_continuous_zero_one_of_isClosed hzero hone hd
  obtain ⟨p, coeff, heval, hb, hap⟩ := exists_bounded_trig_approximation f hf hε
  refine ⟨p, coeff, heval, hb, ?_, ?_⟩
  · intro x hx
    simpa [hf0 hx] using hap x
  · intro x hx
    simpa [hf1 hx] using hap x

/-- Approximate an arc indicator uniformly outside an open neighborhood of its
boundary, with a finite set of frequencies independent of the sampling orbit. -/
theorem exists_arc_polynomial (arc strip : Set UnitAddCircle) (hs : IsOpen strip)
    (hfront : frontier arc ⊆ strip) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : C(UnitAddCircle, ℝ), ∃ coeff : ℤ →₀ ℂ,
      (∀ x, (p x : ℂ) = ∑ k ∈ coeff.support, coeff k * fourier k x) ∧
      (∀ x, p x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x ∉ strip, |p x - arc.indicator (fun _ => (1 : ℝ)) x| < ε := by
  classical
  have hd : Disjoint (closure arcᶜ ∩ stripᶜ) (closure arc ∩ stripᶜ) := by
    apply disjoint_left.mpr
    intro x hx hy
    apply hx.2
    apply hfront
    rw [frontier_eq_closure_inter_closure]
    exact ⟨hy.1, hx.1⟩
  obtain ⟨p, coeff, heval, hb, hz, ho⟩ := exists_separating_trig_polynomial _ _
    (isClosed_closure.inter hs.isClosed_compl) (isClosed_closure.inter hs.isClosed_compl) hd hε
  refine ⟨p, coeff, heval, hb, ?_⟩
  intro x hx
  by_cases ha : x ∈ arc
  · simpa [ha] using ho x ⟨subset_closure ha, hx⟩
  · simpa [ha] using hz x ⟨subset_closure ha, hx⟩

end Erdos361
