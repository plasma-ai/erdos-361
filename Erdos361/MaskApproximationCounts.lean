module

public import Erdos361.ListedCounts
public import Erdos361.CyclicRegularity
import Mathlib.Tactic.Linarith

/-!
# A uniform cutoff for the sparse mask counts

The same Fourier tolerance and target cutoff work for every listed arity up to
the trimming bound. Both depend only on that bound and on the density and
removal thresholds.
-/

@[expose] public section

namespace Erdos361

/-- The Fourier tolerance used to transfer sparse solution counts from a
trimmed maximizing set to a mask of cells of density greater than `θ`. -/
noncomputable def maskFourierTolerance (K : ℕ) (θ γ : ℝ) : ℝ :=
  γ * θ ^ K / (16 * (K + 1))

theorem maskFourierTolerance_pos (K : ℕ) {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) :
    0 < maskFourierTolerance K θ γ := by
  dsimp [maskFourierTolerance]
  positivity

/-- A lower bound on the modulus controls collisions and Fourier errors for
every tested arity. -/
theorem mask_count_cutoff (K : ℕ) {θ γ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hγ : 0 < γ) {n k : ℕ} (hn : 0 < n)
    (hN : 16 * (K.choose 2 : ℝ) / (γ * θ ^ K) ≤ n) (hk : k ≤ K) :
    θ⁻¹ ^ k * ((k.choose 2 : ℝ) / n + k * maskFourierTolerance K θ γ) ≤ γ / 8 := by
  have hscale := mul_pos hγ (pow_pos hθ K)
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hchoose : (k.choose 2 : ℝ) ≤ K.choose 2 := by exact_mod_cast Nat.choose_le_choose 2 hk
  have hbudget := (div_le_iff₀ hscale).mp hN
  have hcollision : (k.choose 2 : ℝ) / n ≤ γ * θ ^ K / 16 := by
    apply (div_le_iff₀ hnr).mpr
    linarith only [hchoose, hbudget]
  have hkr : (k : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast hk.trans (Nat.le_succ K)
  have herror : (k : ℝ) * maskFourierTolerance K θ γ ≤ γ * θ ^ K / 16 := calc
    _ ≤ ((K : ℝ) + 1) * maskFourierTolerance K θ γ :=
      mul_le_mul_of_nonneg_right hkr (maskFourierTolerance_pos K hθ hγ).le
    _ = γ * θ ^ K / 16 := by
      unfold maskFourierTolerance
      field_simp
  rw [inv_pow, inv_mul_eq_div, div_le_iff₀ (pow_pos hθ k)]
  have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ.le hθ1 hk) hγ.le
  linarith only [hcollision, herror, hpow]

/-- The collision error and the sum of the Fourier errors give a count at most
`γ/8` simultaneously for every tested arity. -/
theorem exists_mask_count_cutoff (K : ℕ) {θ γ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hγ : 0 < γ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ k ≤ K,
      θ⁻¹ ^ k * ((k.choose 2 : ℝ) / n + k * maskFourierTolerance K θ γ) ≤ γ / 8 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (16 * (K.choose 2 : ℝ) / (γ * θ ^ K))
  refine ⟨N + 1, Nat.succ_pos _, fun n hn k hk => ?_⟩
  apply mask_count_cutoff K hθ hθ1 hγ ((Nat.succ_pos N).trans_le hn) _ hk
  exact hN.le.trans (by exact_mod_cast (Nat.le_succ N).trans hn)

/-- A rounded mask with heavy occupied cells has few modular solutions on every
listed tuple of arcs. The coefficient hypothesis is exactly the restricted-label
residual furnished by cyclic phase regularity. -/
theorem rounded_mask_listed_count_le {D n k : ℕ} [NeZero n]
    {β : Type*} [DecidableEq β] (π : ZMod n → β) (arc : Fin D → β)
    (hcell : ∀ j x, π x = arc j ↔ InGridCell n j x.val)
    {A : Finset ℕ} (hA : Avoids A n) (B : Finset (ZMod n)) (g : ZMod n → ℝ)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) {θ η : ℝ} (hθ : 0 < θ)
    (hheavy : ∀ x ∈ B, θ ≤ g x)
    (hfourier : ∀ b r, ‖fourierCoeff
      (restrictToLabel π b (fun x => if x.val ∈ A then 1 else 0) - restrictToLabel π b g) r‖ ≤ η)
    (hk : 3 ≤ k) (hfine : k < D) {j : Fin k → Fin D} (hlisted : ListedArcs j) :
    zeroSumCountReal (fun i x => if x ∈ maskArcSlice B (j i) then 1 else 0) ≤
      θ⁻¹ ^ k * ((k.choose 2 : ℝ) / n + k * η) := by
  classical
  let fit (i : Fin k) (x : ZMod n) : ℝ := if π x = arc (j i) then g x else 0
  apply listed_mask_zeroSumCount_le hA hk hfine hlisted B fit hθ
  · intro i x
    by_cases h : π x = arc (j i) <;> simp [fit, h, hg]
  · intro i x hx hgrid
    simpa [fit, (hcell _ _).mpr hgrid] using hheavy x hx
  · intro i r
    have heq : (fun x : ZMod n => (((if x ∈ arcSlice n A (j i) then 1 else 0) -
        fit i x : ℝ) : ℂ)) =
        restrictToLabel π (arc (j i)) (fun x => if x.val ∈ A then 1 else 0) -
        restrictToLabel π (arc (j i)) g := by
      funext x
      by_cases h : π x = arc (j i) <;> by_cases hx : x.val ∈ A <;>
        simp [fit, restrictToLabel, mem_arcSlice, ← hcell, h, hx]
    simpa only [heq] using hfourier (arc (j i)) r

/-- On a set below `n`, the fitted Fourier statistics of its residue image
control the true mask count in every listed tuple of grid arcs. -/
theorem fitted_mask_listed_count_le {D n k : ℕ} [NeZero n]
    {β σ : Type*} [DecidableEq β] (π : ZMod n → β) (arc : Fin D → β)
    (hcell : ∀ j x, π x = arc j ↔ InGridCell n j x.val)
    {A : Finset ℕ} (hA : Avoids A n) (hcap : ∀ a ∈ A, a < n)
    (ρ : ZMod n → σ) (B : Finset (ZMod n)) {θ η : ℝ} (hθ : 0 < θ)
    (hfit : let f := fun x : ZMod n => if x ∈ A.image (fun a : ℕ => (a : ZMod n)) then (1 : ℝ) else 0
      (∀ x, (if x ∈ B then (1 : ℝ) else 0) ≤ cellMean ρ f x / θ) ∧
      ∀ b r, ‖fourierCoeff (restrictToLabel π b f - restrictToLabel π b (cellMean ρ f)) r‖ ≤ η)
    (hk : 3 ≤ k) (hfine : k < D) {j : Fin k → Fin D} (hlisted : ListedArcs j) :
    zeroSumCountReal (fun i x => if x ∈ maskArcSlice B (j i) then 1 else 0) ≤
      θ⁻¹ ^ k * ((k.choose 2 : ℝ) / n + k * η) := by
  classical
  let f (x : ZMod n) : ℝ := if x.val ∈ A then 1 else 0
  have hmem (x : ZMod n) : x ∈ A.image (fun a : ℕ => (a : ZMod n)) ↔ x.val ∈ A := by
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      simpa [ZMod.val_natCast_of_lt (hcap a ha)] using ha
    · intro hx
      exact Finset.mem_image.mpr ⟨x.val, hx, ZMod.natCast_zmod_val x⟩
  have hf (x) : 0 ≤ f x ∧ f x ≤ 1 := by unfold f; split <;> norm_num
  simp only [hmem] at hfit
  apply rounded_mask_listed_count_le π arc hcell hA B (cellMean ρ f)
    (cellMean_unit_interval ρ f hf) hθ _ hfit.2 hk hfine hlisted
  intro x hx
  have h := hfit.1 x
  simpa [hx, le_div_iff₀ hθ] using h

end Erdos361
