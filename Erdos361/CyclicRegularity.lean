module

public import Erdos361.PhaseRegularity
public import Erdos361.FourierEnergy

@[expose] public section

open scoped BigOperators

namespace Erdos361

variable {n : ℕ} [NeZero n] {β γ : Type*}

/-- Multiplying by the negative frequency character in a normalized correlation
computes the Fourier coefficient of the weighted real function. -/
theorem fourierCoeff_weighted_eq_phaseCorrelation (f : ZMod n → ℝ) (w : ZMod n → ℂ)
    (r : ZMod n) :
    fourierCoeff (fun x => (f x : ℂ) * w x) r =
      phaseCorrelation f (fun x => w x * ZMod.stdAddChar (-(x * r))) := by
  rw [fourierCoeff, ZMod.dft_apply, phaseCorrelation, Fintype.expect_eq_sum_div_card, ZMod.card,
    div_eq_inv_mul]
  simp only [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]

/-- A single bounded list of cyclic frequencies controls all Fourier coefficients
of the residual weighted by any unit-bounded function of the initial label. -/
theorem exists_cyclic_regular_list (π : ZMod n → β) (bins : ZMod n → ZMod n → γ)
    (center : γ → ℂ) (hcenter : ∀ b, ‖center b‖ ≤ 1) {η : ℝ} (hη : 0 < η)
    (hbins : ∀ r x, ‖ZMod.stdAddChar (-(x * r)) - center (bins r x)‖ ≤ η / 4)
    (f : ZMod n → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∃ l : List (ZMod n), l.length ≤ ⌈4 / η^2⌉₊ ∧
      ∀ w : β → ℂ, (∀ b, ‖w b‖ ≤ 1) → ∀ r,
      ‖fourierCoeff (fun x => ((f x - cellMean (phaseLabel π bins l) f x : ℝ) : ℂ) * w (π x)) r‖ ≤ η := by
  obtain ⟨l, hl, h⟩ := exists_phase_regular_list π
    (fun r x => ZMod.stdAddChar (-(x * r))) bins center hcenter hη hbins f hf
  refine ⟨l, hl, ?_⟩
  intro w hw r
  rw [fourierCoeff_weighted_eq_phaseCorrelation]
  exact h w hw r

/-- Restrict a real function to one initial label and view it as complex-valued. -/
noncomputable def restrictToLabel [DecidableEq β] (π : ZMod n → β) (b : β)
    (f : ZMod n → ℝ) (x : ZMod n) : ℂ := if π x = b then (f x : ℂ) else 0

/-- All restricted residuals share one partition, so any tuple of initial labels
can subsequently use the same cell averages. -/
theorem exists_cyclic_regular_cells [DecidableEq β] (π : ZMod n → β) (bins : ZMod n → ZMod n → γ)
    (center : γ → ℂ) (hcenter : ∀ b, ‖center b‖ ≤ 1) {η : ℝ} (hη : 0 < η)
    (hbins : ∀ r x, ‖ZMod.stdAddChar (-(x * r)) - center (bins r x)‖ ≤ η / 4)
    (f : ZMod n → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∃ l : List (ZMod n), l.length ≤ ⌈4 / η^2⌉₊ ∧ ∀ b r,
      ‖fourierCoeff (restrictToLabel π b f - restrictToLabel π b (cellMean (phaseLabel π bins l) f)) r‖ ≤ η := by
  obtain ⟨l, hl, h⟩ := exists_cyclic_regular_list π bins center hcenter hη hbins f hf
  refine ⟨l, hl, ?_⟩
  intro b r
  let w : β → ℂ := fun j => if j = b then 1 else 0
  have hw j : ‖w j‖ ≤ 1 := by by_cases hj : j = b <;> simp [w, hj]
  convert h w hw r using 3
  funext x
  by_cases hx : π x = b <;> simp [restrictToLabel, w, hx]

/-- Repeating a constant zero-frequency bin pads the partition to a dimension
that depends only on the error. All the original cells are unchanged. -/
theorem exists_cyclic_regular_dim [DecidableEq β] (π : ZMod n → β) (bins : ZMod n → ZMod n → γ)
    (center : γ → ℂ) (hcenter : ∀ b, ‖center b‖ ≤ 1) {η : ℝ} (hη : 0 < η)
    (hbins : ∀ r x, ‖ZMod.stdAddChar (-(x * r)) - center (bins r x)‖ ≤ η / 4)
    (hzero : ∀ x, bins 0 x = bins 0 0) (f : ZMod n → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∃ ξ : Fin ⌈4 / η^2⌉₊ → ZMod n, ∀ b r,
      ‖fourierCoeff (restrictToLabel π b f -
        restrictToLabel π b (cellMean (fun x => (π x, fun i => bins (ξ i) x)) f)) r‖ ≤ η := by
  classical
  obtain ⟨l, hl, h⟩ := exists_cyclic_regular_cells π bins center hcenter hη hbins f hf
  let ξ (i : Fin ⌈4 / η^2⌉₊) := if hi : i.val < l.length then l.get ⟨i.val, hi⟩ else 0
  let ρ (x : ZMod n) := (π x, fun i => bins (ξ i) x)
  have hcells (x y : ZMod n) : phaseLabel π bins l x = phaseLabel π bins l y ↔ ρ x = ρ y := by
    constructor
    · intro hxy
      refine Prod.ext ?_ ?_
      · exact congrArg (fun z : β × (Fin l.length → γ) => z.1) hxy
      funext i
      by_cases hi : i.val < l.length
      · simpa only [phaseLabel, ρ, ξ, dite_eq_left hi] using
          congrFun (congrArg Prod.snd hxy) ⟨i.val, hi⟩
      · simp only [ρ, ξ, dite_eq_right hi, hzero]
    · intro hxy
      refine Prod.ext ?_ ?_
      · exact congrArg (fun z : β × (Fin ⌈4 / η^2⌉₊ → γ) => z.1) hxy
      funext i
      let j : Fin ⌈4 / η^2⌉₊ := ⟨i.val, i.isLt.trans_le hl⟩
      simpa only [phaseLabel, ρ, ξ, j, dite_eq_left i.isLt] using congrFun (congrArg Prod.snd hxy) j
  have hmean : cellMean ρ f = cellMean (phaseLabel π bins l) f := by
    funext x
    unfold cellMean cellValue
    apply Finset.expect_congr _ (fun _ _ => rfl)
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcells]
  refine ⟨ξ, ?_⟩
  change ∀ b r, ‖fourierCoeff (restrictToLabel π b f - restrictToLabel π b (cellMean ρ f)) r‖ ≤ η
  rwa [hmean]

end Erdos361
