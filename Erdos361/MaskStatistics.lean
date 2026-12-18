module

public import Erdos361.MaskStatisticsApprox
public import Erdos361.MaskStatisticsScores
public import Erdos361.MaskStatisticsRounding
public import Erdos361.FourierMarginals
import Mathlib.Tactic.Linarith

/-!
# Rational scores for the observed masks

The polynomials used to estimate the mask values are chosen once, before the
modulus and its phases. Their supports supply the common finite list of affine
tests. Rounding each score costs at most half the prescribed error.
-/

@[expose] public section

namespace Erdos361

open Finset

/-- A phase vector evaluated on the element `x` of a cyclic group. -/
noncomputable def phaseAt {ι : Type*} {n : ℕ} [NeZero n] (η : ι → ZMod n)
    (x : ZMod n) (i : ι) : UnitAddCircle := ZMod.toAddCircle (η i * x)

/-- Estimates for the means and zero-sum counts of real-valued mask functions
from uniformly bounded trigonometric approximants in mean absolute error. -/
theorem statistic_scores_of_polynomials
    {d : ℕ} {μ γ : Type*} [Fintype μ] (arity : γ → ℕ)
    (hdegree : ∀ t, 2 ≤ arity t) (factor : (t : γ) → Fin (arity t) → μ)
    (f : μ → (Option (Fin d) → UnitAddCircle) → ℝ)
    (hf : ∀ a z, f a z ∈ Set.Icc 0 1)
    (K : ℕ) (hK : ∀ t, arity t ≤ K)
    (p : μ → PhasePolynomial d) (w : μ → (Option (Fin d) → UnitAddCircle) → ℝ)
    (heval : ∀ a z, torusEval z (p a) = (w a z : ℂ)) (hw : ∀ a z, w a z ∈ Set.Icc 0 1)
    {ε : ℝ} (hε : 0 < ε)
    (herr : ∀ a (n : ℕ) [NeZero n] (η : Option (Fin d) → ZMod n),
      (n : ℝ)⁻¹ * ∑ x, |w a (phaseAt η x) - f a (phaseAt η x)| ≤ (ε / 2) / ((K : ℝ) + 1)) :
    ∃ mean : μ → Finset (AffineFreq d) → ℚ, ∃ corr : γ → Finset (AffineFreq d) → ℚ,
      ∀ (n : ℕ) [NeZero n] (η : Option (Fin d) → ZMod n), η none = 1 →
        let pattern := AffineFreq.pattern (momentRows p) (fun i => η (some i))
        (∀ a, |(n : ℝ)⁻¹ * ∑ x, f a (phaseAt η x) - (mean a pattern : ℝ)| ≤ ε) ∧
        ∀ t, |(zeroSumCount (fun i x => (f (factor t i) (phaseAt η x) : ℂ))).re -
          (corr t pattern : ℝ)| ≤ ε := by
  classical
  let cap : ℝ := (K : ℝ) + 1
  have hcap : (1 : ℝ) ≤ cap := by dsimp [cap]; linarith [Nat.cast_nonneg (α := ℝ) K]
  have hKpos : (0 : ℝ) < cap := zero_lt_one.trans_le hcap
  let δ := (ε / 2) / cap
  have hδ : 0 < δ := div_pos (half_pos hε) hKpos
  have hbudget : cap * δ = ε / 2 := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hKpos.ne'
  have hδle : δ ≤ ε / 2 := by
    rw [← hbudget]
    exact le_mul_of_one_le_left hδ.le hcap
  let base (t : γ) : Fin (arity t) := ⟨0, by have := hdegree t; omega⟩
  choose mean hmean using fun a =>
    exists_rat_approx_fun (fun pat => (meanScore (p a) pat).re) (half_pos hε)
  choose corr hcorr using fun t =>
    exists_rat_approx_fun (fun pat => (correlationScore (fun i => p (factor t i)) (base t) pat).re)
      (half_pos hε)
  refine ⟨mean, corr, ?_⟩
  intro n _ η hη
  dsimp only
  let pat := AffineFreq.pattern (momentRows p) (fun i => η (some i))
  have hmeanerr (a : μ) :
      (n : ℝ)⁻¹ * ∑ x, ‖(f a (phaseAt η x) : ℂ) - (w a (phaseAt η x) : ℂ)‖ ≤ δ := by
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      using herr a n η
  have unit (g : μ → (Option (Fin d) → UnitAddCircle) → ℝ)
      (hg : ∀ a z, g a z ∈ Set.Icc 0 1) (a : μ) (x : ZMod n) :
      ‖(g a (phaseAt η x) : ℂ)‖ ≤ 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hg a _).1] using (hg a (phaseAt η x)).2
  constructor
  · intro a
    have hscore := meanScore_eq (p a) (momentRows p) (fun _ h => mem_momentRows p h) η hη
    change (n : ℂ)⁻¹ * ∑ x, torusEval (phaseAt η x) (p a) = meanScore (p a) pat at hscore
    simp_rw [heval] at hscore
    have hdist := (norm_mean_sub_le_l1 (fun x => (f a (phaseAt η x) : ℂ))
      (fun x => (w a (phaseAt η x) : ℂ))).trans (hmeanerr a)
    rw [hscore] at hdist
    have hreal := (Complex.abs_re_le_norm _).trans hdist
    have hcast : (n : ℂ)⁻¹ * ∑ x, (f a (phaseAt η x) : ℂ) =
        ((n : ℝ)⁻¹ * ∑ x, f a (phaseAt η x) : ℝ) := by push_cast; rfl
    rw [hcast, Complex.sub_re, Complex.ofReal_re] at hreal
    calc
      _ ≤ _ := abs_sub_le _ (meanScore (p a) pat).re _
      _ ≤ ε := by linarith [hmean a pat]
  · intro t
    let pp := fun i => p (factor t i)
    have hscore := correlationScore_eq pp (base t) (momentRows p)
      (fun i a ha b hb => sub_mem_momentRows p ha hb) η hη
    change zeroSumCount (fun i x => torusEval (phaseAt η x) (pp i)) =
      correlationScore pp (base t) pat at hscore
    simp only [pp, heval] at hscore
    have hk : 2 ≤ Fintype.card (Fin (arity t)) := by simpa using hdegree t
    have hdist := norm_zeroSumCount_sub_le_sum_l1 hk
      (fun i x => (f (factor t i) (phaseAt η x) : ℂ))
      (fun i x => (w (factor t i) (phaseAt η x) : ℂ))
      (fun i => unit f hf _) (fun i => unit w hw _)
    rw [hscore] at hdist
    have harity : (arity t : ℝ) ≤ cap := by
      have ht : (arity t : ℝ) ≤ K := by exact_mod_cast hK t
      dsimp [cap]
      linarith
    have hsum := sum_le_sum (fun (i : Fin (arity t)) (_ : i ∈ univ) => hmeanerr (factor t i))
    have htcap : (arity t : ℝ) * δ ≤ ε / 2 := by
      rw [← hbudget]
      exact mul_le_mul_of_nonneg_right harity hδ.le
    have hreal := (Complex.abs_re_le_norm _).trans (hdist.trans (hsum.trans
      (by simpa using htcap)))
    rw [Complex.sub_re] at hreal
    calc
      _ ≤ _ := abs_sub_le _ (correlationScore pp (base t) pat).re _
      _ ≤ ε := by linarith [hcorr t pat]

/-- Polynomial approximants available at every tolerance give rational scores
for the means and correlations. -/
theorem exists_statistic_scores_of_polynomials
    {d : ℕ} {μ γ : Type*} [Fintype μ] [Fintype γ] (arity : γ → ℕ)
    (hdegree : ∀ t, 2 ≤ arity t) (factor : (t : γ) → Fin (arity t) → μ)
    (f : μ → (Option (Fin d) → UnitAddCircle) → ℝ)
    (hf : ∀ a z, f a z ∈ Set.Icc 0 1)
    (happrox : ∀ δ : ℝ, 0 < δ →
      ∃ p : μ → PhasePolynomial d, ∃ w : μ → (Option (Fin d) → UnitAddCircle) → ℝ,
        (∀ a z, torusEval z (p a) = (w a z : ℂ)) ∧ (∀ a z, w a z ∈ Set.Icc 0 1) ∧
        ∀ a (n : ℕ) [NeZero n] (η : Option (Fin d) → ZMod n),
          (n : ℝ)⁻¹ * ∑ x, |w a (phaseAt η x) - f a (phaseAt η x)| ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ tests : Finset (AffineFreq d),
      ∃ mean : μ → Finset (AffineFreq d) → ℚ, ∃ corr : γ → Finset (AffineFreq d) → ℚ,
      ∀ (n : ℕ) [NeZero n] (η : Option (Fin d) → ZMod n), η none = 1 →
        let pattern := AffineFreq.pattern tests (fun i => η (some i))
        (∀ a, |(n : ℝ)⁻¹ * ∑ x, f a (phaseAt η x) - (mean a pattern : ℝ)| ≤ ε) ∧
        ∀ t, |(zeroSumCount (fun i x => (f (factor t i) (phaseAt η x) : ℂ))).re -
          (corr t pattern : ℝ)| ≤ ε := by
  classical
  let K := univ.sup arity
  let δ := (ε / 2) / ((K : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨p, w, heval, hw, herr⟩ := happrox δ hδ
  obtain ⟨mean, corr, h⟩ := statistic_scores_of_polynomials arity hdegree factor
    f hf K (fun t => le_sup (f := arity) (mem_univ t)) p w heval hw hε herr
  exact ⟨momentRows p, mean, corr, h⟩

/-- For a finite circle partition on each coordinate, the density of every
listed mask and every listed zero-sum correlation can be approximated to a
prescribed accuracy by rational scores depending on one finite set of affine
tests. The same rows and scores work for every positive modulus and phase assignment. -/
theorem exists_mask_statistic_scores {d : ℕ} {μ γ : Type*} [Fintype μ] [Fintype γ]
    {B : Option (Fin d) → Type*} [∀ i, Fintype (B i)]
    (label : (i : Option (Fin d)) → UnitAddCircle → B i)
    (hboundary : ∀ i b, (frontier {z | label i z = b}).Finite)
    (mask : μ → Finset ((i : Option (Fin d)) → B i))
    (arity : γ → ℕ) (hdegree : ∀ t, 2 ≤ arity t)
    (factor : (t : γ) → Fin (arity t) → μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ tests : Finset (AffineFreq d),
      ∃ mean : μ → Finset (AffineFreq d) → ℚ, ∃ corr : γ → Finset (AffineFreq d) → ℚ,
      ∀ (n : ℕ) [NeZero n] (η : Option (Fin d) → ZMod n), η none = 1 →
        let pattern := AffineFreq.pattern tests (fun i => η (some i))
        (∀ a, |(n : ℝ)⁻¹ * ∑ x, phaseMaskIndicator label (mask a) (phaseAt η x) -
          (mean a pattern : ℝ)| ≤ ε) ∧
        ∀ t, |(zeroSumCount (fun i x =>
            (phaseMaskIndicator label (mask (factor t i)) (phaseAt η x) : ℂ))).re -
          (corr t pattern : ℝ)| ≤ ε := by
  classical
  apply exists_statistic_scores_of_polynomials arity hdegree factor
    (fun a => phaseMaskIndicator label (mask a)) _ _ hε
  · intro a z
    simp only [phaseMaskIndicator]
    split <;> simp
  · intro δ hδ
    exact exists_mask_polynomials label hboundary mask hδ

end Erdos361
