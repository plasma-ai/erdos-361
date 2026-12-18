module

public import Erdos361.ArcBoundary
public import Erdos361.ArcSmoothing

/-!
# Trigonometric approximation on all cyclic orbits

Outside a neighborhood of the frontier, the two classes of an indicator are
separated by closed sets. Adding the finitely many points on small grids to
their respective classes also controls any atoms at the frontier.
-/

public section

open Finset Set

namespace Erdos361

private theorem closed_cores (s strip : Set UnitAddCircle) (hstrip : IsOpen strip)
    (hf : frontier s ⊆ strip) (D : Finset UnitAddCircle) :
    ∃ K₀ K₁ : Set UnitAddCircle, IsClosed K₀ ∧ IsClosed K₁ ∧ Disjoint K₀ K₁ ∧
      ∀ x, (x ∉ strip ∨ x ∈ D) → (x ∉ s → x ∈ K₀) ∧ (x ∈ s → x ∈ K₁) := by
  let K (t : Set UnitAddCircle) := (closure t ∩ stripᶜ) ∪ ((D : Set UnitAddCircle) ∩ t)
  have hclosed (t : Set UnitAddCircle) : IsClosed (K t) :=
    (isClosed_closure.inter hstrip.isClosed_compl).union (D.finite_toSet.inter_of_left t).isClosed
  have hbd {x : UnitAddCircle} (h₀ : x ∈ closure sᶜ) (h₁ : x ∈ closure s) : x ∈ strip := by
    apply hf
    rw [frontier_eq_closure_inter_closure]
    exact ⟨h₁, h₀⟩
  have dis : Disjoint (K sᶜ) (K s) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with h | h <;> rcases hy with h' | h'
    · exact h.2 (hbd h.1 h'.1)
    · exact h.2 (hbd h.1 (subset_closure h'.2))
    · exact h'.2 (hbd (subset_closure h.2) h'.1)
    · exact h.2 h'.2
  refine ⟨K sᶜ, K s, hclosed _, hclosed _, dis, ?_⟩
  intro x hx
  have includeClass (t : Set UnitAddCircle) (ht : x ∈ t) : x ∈ K t :=
    hx.elim (fun h => Or.inl ⟨subset_closure ht, h⟩) (fun h => Or.inr ⟨h, ht⟩)
  exact ⟨includeClass sᶜ, includeClass s⟩

/-- Rewrite a sum on the cyclic grid using its representatives in `[0,1)`. -/
theorem sum_circle_grid (q : ℕ) [NeZero q] (v : UnitAddCircle → ℝ) :
    ∑ j : ZMod q, v (ZMod.toAddCircle j) =
      ∑ j ∈ Finset.range q, v (((j : ℝ) / q : ℝ) : UnitAddCircle) := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    simp_rw [ZMod.toAddCircle_apply]
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => v (((j : ℝ) / (m+1 : ℕ) : ℝ) : UnitAddCircle)) _

/-- One bounded real trigonometric polynomial approximates a fixed indicator
in mean on every finite cyclic grid, including grids meeting its frontier. -/
theorem exists_uniform_orbit_polynomial (s : Set UnitAddCircle) (hs : (frontier s).Finite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : C(UnitAddCircle, ℝ), ∃ coeff : ℤ →₀ ℂ,
      (∀ x, (p x : ℂ) = ∑ k ∈ coeff.support, coeff k * fourier k x) ∧
      (∀ x, p x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ (q : ℕ) [NeZero q], (q : ℝ)⁻¹ * ∑ j : ZMod q,
        |p (ZMod.toAddCircle j) - s.indicator (fun _ => (1 : ℝ)) (ZMod.toAddCircle j)| ≤ ε := by
  classical
  have he : 0 < ε / 2 := half_pos hε
  obtain ⟨ts, hts⟩ := exists_frontier_lifts hs
  obtain ⟨β, hβ, R, hsize⟩ := exists_gridBoundary_mass_le ts he
  let strip := circleStrips ts β
  have hfront : frontier s ⊆ strip := by
    rw [hts]
    rintro x ⟨t, ht, rfl⟩
    exact coe_mem_circleStrips ht hβ
  let grid (q j : ℕ) : UnitAddCircle := (((j : ℝ) / q : ℝ) : UnitAddCircle)
  let D := (Finset.range (R+1)).biUnion fun q => (Finset.range q).image (grid q)
  obtain ⟨K₀, K₁, h₀, h₁, hd, hK⟩ := closed_cores s strip (isOpen_circleStrips ts β) hfront D
  obtain ⟨p, coeff, hpoly, hb, hz, ho⟩ := exists_separating_trig_polynomial K₀ K₁ h₀ h₁ hd he
  refine ⟨p, coeff, hpoly, hb, ?_⟩
  intro q inst
  let err (x : UnitAddCircle) := |p x - s.indicator (fun _ => (1 : ℝ)) x|
  have hgood (x : UnitAddCircle) (hx : x ∉ strip ∨ x ∈ D) : err x ≤ ε/2 := by
    by_cases ha : x ∈ s
    · simpa [err, ha] using (ho x ((hK x hx).2 ha)).le
    · simpa [err, ha] using (hz x ((hK x hx).1 ha)).le
  have hunit (x : UnitAddCircle) : err x ≤ 1 := by
    obtain ⟨hlo, hhi⟩ := hb x
    by_cases hx : x ∈ s
    · simpa [err, hx, abs_of_nonpos (sub_nonpos.mpr hhi)] using (show -(p x - 1) ≤ 1 by linarith)
    · simpa [err, hx, abs_of_nonneg hlo] using hhi
  let B := if q ≤ R then ∅ else ts.biUnion (fun t => gridWindow q (t-β) (t+β))
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hB : (B.card : ℝ) / q ≤ ε / 2 := by
    by_cases h : q ≤ R
    · simpa [B, h] using he.le
    · simpa [B, h] using (hsize q (by omega)).2
  have heach (j : ℕ) (hj : j ∈ Finset.range q) :
      err (grid q j) ≤ ε / 2 + if j ∈ B then 1 else 0 := by
    split_ifs with hjB
    · linarith [hunit (grid q j)]
    rw [add_zero]
    apply hgood
    by_cases h : q ≤ R
    · right
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩
    · left
      intro hx
      apply hjB
      simpa [B, h] using mem_gridBoundary_of_mem_circleStrips (Finset.mem_range.mp hj) hx
  change (q : ℝ)⁻¹ * (∑ j : ZMod q, err (ZMod.toAddCircle j)) ≤ ε
  rw [sum_circle_grid, ← div_eq_inv_mul]
  apply (div_le_iff₀ hqr).mpr
  have hsum := Finset.sum_le_sum heach
  have hind : (∑ j ∈ Finset.range q, (if j ∈ B then (1:ℝ) else 0)) ≤ B.card := by
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card (show (Finset.range q).filter (· ∈ B) ⊆ B from
      fun j hj => (Finset.mem_filter.mp hj).2)
  calc
    _ ≤ ∑ j ∈ Finset.range q, (ε / 2 + if j ∈ B then (1 : ℝ) else 0) := hsum
    _ ≤ q * (ε / 2) + B.card := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact add_le_add_right hind _
    _ ≤ ε * q := by linarith [(div_le_iff₀ hqr).mp hB]

end Erdos361
