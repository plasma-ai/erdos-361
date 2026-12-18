module

public import Erdos361.MaskStatistics
public import Erdos361.MaskApproximationDomain
public import Erdos361.MaskApproximationRepair
public import Erdos361.GridCharacterApproximation
public import Erdos361.CircleGridGeometry
public import Erdos361.FourierMaskBound
public import Erdos361.BoundedOrbitApproximation
import Mathlib.Tactic.Linarith

/-!
# Scores for grid masks and their listed tuples

The first coordinate records the open arc of the residue itself. The other
coordinates use the chosen cyclic frequencies. The density and all the
listed zero-sum tests use a common finite set of integer affine rows.
-/

@[expose] public section

namespace Erdos361

open Finset

/-- A collection of cells from the first grid and the `d` auxiliary grids. -/
abbrev GridBoxMask (D H d : ℕ) := Finset ((Fin D × Bool) × (Fin d → Fin H × Bool))

private abbrev gridSlots (D H : ℕ) {d : ℕ} (i : Option (Fin d)) :=
  Fin (i.elim D (fun _ => H)) × Bool

private noncomputable def slotLabel (D H d : ℕ) [NeZero D] [NeZero H] :
    (i : Option (Fin d)) → UnitAddCircle → gridSlots D H i
  | none => circleGridLabel D
  | some _ => circleGridLabel H

private noncomputable def slotMask {D H d : ℕ} (M : GridBoxMask D H d) (j : Option (Fin D)) :
    Finset ((i : Option (Fin d)) → gridSlots D H i) := by
  classical
  exact univ.filter fun b =>
    (b none, fun i => b (some i)) ∈ M ∧ j.elim True (fun v => b none = (v, false))

private def gridPhase {n d : ℕ} (ξ : Fin d → ZMod n) (i : Option (Fin d)) : ZMod n :=
  i.elim 1 ξ

private theorem mem_slotMask {D H d : ℕ} (M : GridBoxMask D H d) (j : Option (Fin D))
    (b : (i : Option (Fin d)) → gridSlots D H i) :
    b ∈ slotMask M j ↔ (b none, fun i => b (some i)) ∈ M ∧
      j.elim True (fun v => b none = (v, false)) := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨mem_univ _, h⟩⟩

private theorem mem_gridPoints {D H d n : ℕ} [NeZero D] [NeZero H] [NeZero n]
    (ξ : Fin d → ZMod n) (M : GridBoxMask D H d) (x : ZMod n) :
    x ∈ gridMaskPoints ξ M ↔ gridBoxLabel D H ξ x ∈ M := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨mem_univ _, h⟩⟩

private theorem indicator_gridMask {D H d n : ℕ} [NeZero D] [NeZero H] [NeZero n]
    (ξ : Fin d → ZMod n) (M : GridBoxMask D H d) (x : ZMod n) :
    phaseMaskIndicator (slotLabel D H d) (slotMask M none) (phaseAt (gridPhase ξ) x) =
      if x ∈ gridMaskPoints ξ M then 1 else 0 := by
  classical
  unfold phaseMaskIndicator
  congr 1
  apply propext
  rw [mem_slotMask, mem_gridPoints]
  simp [slotLabel, phaseAt, gridPhase, gridBoxLabel]
  exact Iff.rfl

private theorem indicator_gridMaskCell {D H d n : ℕ} [NeZero D] [NeZero H] [NeZero n]
    (ξ : Fin d → ZMod n) (M : GridBoxMask D H d) (j : Fin D) (x : ZMod n) :
    phaseMaskIndicator (slotLabel D H d) (slotMask M (some j)) (phaseAt (gridPhase ξ) x) =
      if x ∈ gridMaskCell (gridMaskPoints ξ M) j then 1 else 0 := by
  classical
  have hcell : x ∈ gridMaskCell (gridMaskPoints ξ M) j ↔
      x ∈ gridMaskPoints ξ M ∧ InGridCell n j x.val := Finset.mem_filter
  unfold phaseMaskIndicator
  congr 1
  apply propext
  rw [mem_slotMask, hcell, mem_gridPoints]
  simp [slotLabel, phaseAt, gridPhase, gridBoxLabel]
  exact and_congr Iff.rfl (circleGridLabel_zmod_open_iff x j)

private noncomputable def gridEndpointLifts (H : ℕ) : Finset ℝ := by
  classical
  exact (Finset.univ : Finset (Fin H)).image (fun j => (j.val : ℝ) / H)

private theorem gridEndpointLifts_card_le (H : ℕ) : (gridEndpointLifts H).card ≤ H := by
  classical
  simpa [gridEndpointLifts] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin H)))
    (f := fun j => (j.val : ℝ) / H))

private theorem frontier_gridLabel_subset (H : ℕ) [NeZero H] (b : Fin H × Bool) :
    frontier {z | circleGridLabel H z = b} ⊆
      (fun t : ℝ => (t : UnitAddCircle)) '' (gridEndpointLifts H : Set ℝ) := by
  classical
  have hmem (j : Fin H) : (((j.val : ℝ) / H : ℝ) : UnitAddCircle) ∈
      (fun t : ℝ => (t : UnitAddCircle)) '' (gridEndpointLifts H : Set ℝ) := by
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), rfl⟩
  obtain ⟨j, b⟩ := b
  cases b with
  | true =>
    rw [circleGridLabel_endpoint_fiber]
    intro z hz
    have h := frontier_subset_closure hz
    rw [isClosed_singleton.closure_eq, Set.mem_singleton_iff] at h
    exact h ▸ hmem j
  | false =>
    rw [circleGridLabel_open_fiber]
    intro z hz
    rcases Set.mem_insert_iff.mp (frontier_circleArc_subset _ _ hz) with rfl | hz
    · exact hmem j
    rw [Set.mem_singleton_iff] at hz
    subst z
    by_cases h : j.val + 1 < H
    · simpa only [Nat.cast_succ] using hmem ⟨j.val + 1, h⟩
    · have he : (j.val : ℝ) + 1 = H := by exact_mod_cast (show j.val + 1 = H by omega)
      have hH : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne H)
      have h1 : ((1 : ℝ) : UnitAddCircle) = 0 := by
        exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨1, by simp⟩
      rw [he, div_self hH, h1]
      have hzero := hmem (⟨0, NeZero.pos H⟩ : Fin H)
      simpa only [Nat.cast_zero, zero_div, QuotientAddGroup.mk_zero] using hzero

/-- One pattern of affine tests approximates the mask density and all listed
correlations of its open first-coordinate slices, for every modulus and mask. -/
theorem exists_grid_mask_scores (D H d K : ℕ) [NeZero D] [NeZero H]
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ tests : Finset (AffineFreq d), ∃ mean : GridBoxMask D H d → Finset (AffineFreq d) → ℚ,
      ∃ corr : GridBoxMask D H d → ↥(gridPatterns D K) → Finset (AffineFreq d) → ℚ,
        ∀ (n : ℕ) [NeZero n] (ξ : Fin d → ZMod n) (M : GridBoxMask D H d),
          let p := AffineFreq.pattern tests ξ
          (|((gridMaskPoints ξ M).card : ℝ) / n - (mean M p : ℝ)| ≤ ρ) ∧
          ∀ t : ↥(gridPatterns D K),
            |zeroSumCountReal (fun i x => if x ∈ gridMaskCell (gridMaskPoints ξ M) (t.val.2 i)
                then 1 else 0) - (corr M t p : ℝ)| ≤ ρ := by
  classical
  let arity := fun t : GridBoxMask D H d × ↥(gridPatterns D K) => t.2.val.1
  let factor (t : GridBoxMask D H d × ↥(gridPatterns D K)) (i : Fin (arity t)) :=
    (t.1, some (t.2.val.2 i))
  have hdegree (t : GridBoxMask D H d × ↥(gridPatterns D K)) : 2 ≤ arity t :=
    le_trans (by decide : 2 ≤ 3) ((mem_gridPatterns _).mp t.2.property).1
  have hfrontier (i : Option (Fin d)) (b : gridSlots D H i) :
      (frontier {z | slotLabel D H d i z = b}).Finite := by
    cases i with
    | none => exact finite_frontier_circleGridLabel_fiber D b
    | some _ => exact finite_frontier_circleGridLabel_fiber H b
  obtain ⟨tests, m, c, h⟩ := exists_mask_statistic_scores (slotLabel D H d) hfrontier
    (fun a : GridBoxMask D H d × Option (Fin D) => slotMask a.1 a.2) arity hdegree factor hρ
  refine ⟨tests, fun M p => m (M, none) p, fun M t p => c (M, t) p, ?_⟩
  intro n _ ξ M
  obtain ⟨hm, hc⟩ := h n (gridPhase ξ) rfl
  constructor
  · simpa only [indicator_gridMask, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter, div_eq_inv_mul, gridPhase, Option.elim_some] using hm (M, none)
  · intro t
    have ht := hc (M, t)
    simp only [factor, indicator_gridMaskCell, ← ofReal_zeroSumCountReal, Complex.ofReal_re] at ht
    exact ht

/-- Grid masks have rational scores at precision `1 / p` from affine rows with
an explicit bound on every entry and on the number of rows. -/
theorem exists_grid_mask_scores_bounded (D H d K p : ℕ) [NeZero D] [NeZero H] (hp : 0 < p) :
    ∃ tests : Finset (AffineFreq d),
      (∀ a ∈ tests, (∀ i, (a.1 i).natAbs ≤ gridScoreRowBound D H d K p) ∧
        a.2.natAbs ≤ gridScoreRowBound D H d K p) ∧
      tests.card ≤ (2 * gridScoreRowBound D H d K p + 1) ^ (d + 1) ∧
      ∃ mean : GridBoxMask D H d → Finset (AffineFreq d) → ℚ,
      ∃ corr : GridBoxMask D H d → ↥(gridPatterns D K) → Finset (AffineFreq d) → ℚ,
        ∀ (n : ℕ) [NeZero n] (ξ : Fin d → ZMod n) (M : GridBoxMask D H d),
          let pattern := AffineFreq.pattern tests ξ
          (|((gridMaskPoints ξ M).card : ℝ) / n - (mean M pattern : ℝ)| ≤ (1 : ℝ) / p) ∧
          ∀ t : ↥(gridPatterns D K),
            |zeroSumCountReal (fun i x => if x ∈ gridMaskCell (gridMaskPoints ξ M) (t.val.2 i)
                then 1 else 0) - (corr M t pattern : ℝ)| ≤ (1 : ℝ) / p := by
  classical
  let S := gridScoreScale D H d K p
  let L (i : Option (Fin d)) := i.elim D (fun _ => H)
  let label := slotLabel D H d
  let mask (a : GridBoxMask D H d × Option (Fin D)) := slotMask a.1 a.2
  let f a := phaseMaskIndicator label (mask a)
  have hf (a : GridBoxMask D H d × Option (Fin D)) (z : Option (Fin d) → UnitAddCircle) :
      f a z ∈ Set.Icc 0 1 := by
    dsimp [f, phaseMaskIndicator]
    split <;> simp
  have hfront (i : Option (Fin d)) (b : gridSlots D H i) :
      frontier {z | label i z = b} ⊆
        (fun t : ℝ => (t : UnitAddCircle)) '' (gridEndpointLifts (L i) : Set ℝ) := by
    cases i with
    | none => exact frontier_gridLabel_subset D b
    | some _ => exact frontier_gridLabel_subset H b
  choose weight coeff hcoeff heval hw htot herr using fun i =>
    exists_bounded_orbit_label_weights (label i) (gridEndpointLifts (L i)) (hfront i) S
  let A : ℝ := 3 * ((max D H : ℕ) : ℝ) + 1
  let δ : ℝ := A / ((S : ℝ) + 1)
  have hδ : 0 ≤ δ := by dsimp [δ, A]; positivity
  have hphase (i : Option (Fin d)) (n : ℕ) [NeZero n] (r : ZMod n) (b : gridSlots D H i) :
      (n : ℝ)⁻¹ * ∑ x : ZMod n, |weight i b (ZMod.toAddCircle (r * x)) -
        ({z | label i z = b} : Set UnitAddCircle).indicator (fun _ => (1 : ℝ))
          (ZMod.toAddCircle (r * x))| ≤ δ := by
    let q := addOrderOf r
    let : NeZero q := ⟨(addOrderOf_pos r).ne'⟩
    let e (z : UnitAddCircle) := |weight i b z - ({z | label i z = b} : Set UnitAddCircle).indicator
      (fun _ => (1 : ℝ)) z|
    have h := mean_phase_eq_mean_grid r (q := q) rfl e
    simp only [Fintype.expect_eq_sum_div_card, ZMod.card, div_eq_inv_mul] at h
    change (n : ℝ)⁻¹ * (∑ x : ZMod n, e (ZMod.toAddCircle (r * x))) ≤ δ
    rw [h]
    apply (herr i q b).trans
    have hL : L i ≤ max D H := by
      cases i with
      | none => exact le_max_left ..
      | some _ => exact le_max_right ..
    have hc : ((gridEndpointLifts (L i)).card : ℝ) ≤ (max D H : ℕ) := by
      exact_mod_cast (gridEndpointLifts_card_le (L i)).trans hL
    dsimp [δ, A]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨w, hval, hunit, herror⟩ := mask_polynomials_of_weights label mask weight coeff
    heval hw (fun i z => (htot i z).le) hδ hphase
  let C : ℝ := ((2 * D * (2 * H) ^ d : ℕ) : ℝ) * (d + 1)
  have hC : (Fintype.card ((i : Option (Fin d)) → gridSlots D H i) : ℝ) *
      Fintype.card (Option (Fin d)) = C := by
    simp [C, Fintype.card_pi, Fintype.prod_option, gridSlots, mul_comm]
  have hS : (S : ℝ) = 2 * A * (C + 1) * ((K : ℝ) + 1) * p := by
    dsimp [S, A, C, gridScoreScale]
    push_cast
    ring
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hCδ : C * δ ≤ ((1 : ℝ) / p / 2) / ((K : ℝ) + 1) := by
    dsimp [δ]
    rw [← mul_div_assoc, div_div, div_div,
      div_le_div_iff₀ (by positivity) (by positivity), hS]
    calc
      C * A * (p * (2 * ((K : ℝ) + 1))) = 2 * A * C * ((K : ℝ) + 1) * p := by ring
      _ ≤ 2 * A * (C + 1) * ((K : ℝ) + 1) * p := by
        gcongr
        linarith
      _ ≤ _ := by linarith
  let arity := fun t : GridBoxMask D H d × ↥(gridPatterns D K) => t.2.val.1
  let factor (t : GridBoxMask D H d × ↥(gridPatterns D K)) (i : Fin (arity t)) :=
    (t.1, some (t.2.val.2 i))
  have hdegree (t : GridBoxMask D H d × ↥(gridPatterns D K)) : 2 ≤ arity t :=
    le_trans (by decide : 2 ≤ 3) ((mem_gridPatterns _).mp t.2.property).1
  let poly (a : GridBoxMask D H d × Option (Fin D)) : PhasePolynomial d := maskPolynomial (mask a) coeff
  have hmax (a : GridBoxMask D H d × ↥(gridPatterns D K)) : arity a ≤ K :=
    ((mem_gridPatterns _).mp a.2.property).2.1
  obtain ⟨mean, corr, hscores⟩ := statistic_scores_of_polynomials arity hdegree factor f hf K hmax
    poly w hval hunit (one_div_pos.mpr hpR) (fun a n _ η => by
      refine (herror a n η).trans ?_
      rwa [hC])
  have hrows (a : AffineFreq d) (ha : a ∈ momentRows poly) :
      (∀ i, (a.1 i).natAbs ≤ gridScoreRowBound D H d K p) ∧
        a.2.natAbs ≤ gridScoreRowBound D H d K p :=
    momentRows_natAbs_le poly (fun a _ hk => natAbs_le_of_mem_maskPolynomial_support (mask a) coeff hcoeff hk) ha
  refine ⟨momentRows poly, hrows, card_affine_rows_le _ hrows, fun M q => mean (M, none) q,
    fun M t q => corr (M, t) q, ?_⟩
  intro n _ ξ M
  obtain ⟨hm, hc⟩ := hscores n (gridPhase ξ) rfl
  constructor
  · simpa only [f, mask, label, indicator_gridMask, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter, div_eq_inv_mul, gridPhase, Option.elim_some] using hm (M, none)
  · intro t
    have ht := hc (M, t)
    simp only [f, mask, label, factor, indicator_gridMaskCell, ← ofReal_zeroSumCountReal, Complex.ofReal_re] at ht
    exact ht

end Erdos361
