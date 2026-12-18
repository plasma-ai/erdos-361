module

public import Erdos361.MaskStatisticsDisjointization
public import Erdos361.OrbitApproximation

/-!
# Simultaneous approximation of disjoint arcs on cyclic orbits

The polynomials and their Fourier coefficients depend on the arcs and the
requested accuracy. Each sampled grid satisfies the same mean error bound.
-/

public section

namespace Erdos361
open Finset Set

/-- A finite family of disjoint sets with finite frontiers has simultaneous
trigonometric approximants of total mass at most one. Their error in normalized
counting measure is bounded uniformly over all finite cyclic grids. -/
theorem exists_disjoint_orbit_polynomials {ι : Type*} [Fintype ι] [LinearOrder ι]
    (s : ι → Set UnitAddCircle) (hfront : ∀ i, (frontier (s i)).Finite)
    (hdisj : ∀ i j, i ≠ j → Disjoint (s i) (s j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ι → UnitAddCircle → ℝ, ∃ coeff : ι → ℤ →₀ ℂ,
      (∀ i x, (p i x : ℂ) = ∑ k ∈ (coeff i).support, coeff i k * fourier k x) ∧
      (∀ i x, p i x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, ∑ i, p i x ≤ 1) ∧
      ∀ (q : ℕ) [NeZero q] (i : ι), (q : ℝ)⁻¹ * ∑ j : ZMod q,
        |p i (ZMod.toAddCircle j) - (s i).indicator (fun _ => (1 : ℝ)) (ZMod.toAddCircle j)|
        ≤ ε := by
  classical
  let δ := ε / ((Fintype.card ι : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  choose f c heval hb harr using fun i => exists_uniform_orbit_polynomial (s i) (hfront i) hδ
  choose coeff hcoeff using disjointWeight_expansion (fun i x => f i x) c heval
  refine ⟨fun i x => disjointWeight (fun j => f j x) i, coeff, hcoeff,
    fun i x => disjointWeight_mem_unitInterval _ (fun j => hb j x) i,
    fun x => sum_disjointWeight_le_one _ (fun j => hb j x), ?_⟩
  intro q inst i
  let P (i : ι) (x : ZMod q) := ZMod.toAddCircle x ∈ s i
  have hP (x : ZMod q) (i j : ι) (hi : P i x) (hj : P j x) : i = j := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj i j hne) hi hj
  have h := disjointWeight_mean_error_le (fun j x => f j (ZMod.toAddCircle x))
    (fun j x => hb j _) P hP i
  simp only [ZMod.card, P] at h
  calc
    _ ≤ _ := h
    _ ≤ ∑ _ : ι, δ := sum_le_sum fun j _ => harr j q
    _ ≤ ε := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      have hden : 0 < (Fintype.card ι : ℝ) + 1 := by positivity
      rw [show ε = ((Fintype.card ι : ℝ) + 1) * δ from by dsimp [δ]; field_simp]
      exact mul_le_mul_of_nonneg_right (by linarith) hδ.le

end Erdos361
