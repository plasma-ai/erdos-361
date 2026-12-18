module

public import Erdos361.ComputableCycleRemoval
public import Erdos361.ComputableRationals
public import Erdos361.UniformGridMasks
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Explicit parameters for the uniform grid mask estimates

For positive rational inputs the two denominators suffice to choose a common
reciprocal for the trimming cutoff and heavy-cell threshold. The removal
threshold is another reciprocal, derived from a bound on the number of
tested positions. All grid sizes and the modulus cutoff are natural formulas.
-/

open scoped ComplexConjugate

public section

namespace Erdos361

/-- The arity bound and the denominator of the trimming cutoff. -/
def computableGridK (p : ComputedTableInput) : ℕ :=
  4 * ((p.1.2 + 1) + (p.2.2 + 1) + 1)

/-- The first-coordinate grid width. -/
def computableGridD (p : ComputedTableInput) : ℕ :=
  2 * (computableGridK p + 1) * computableGridK p * (p.1.2 + 1)

/-- The grid index of the trimming cutoff. -/
def computableGridL (p : ComputedTableInput) : ℕ :=
  2 * (computableGridK p + 1) * (p.1.2 + 1)

/-- The grid index of the right endpoint. -/
def computableGridR (p : ComputedTableInput) : ℕ :=
  2 * (computableGridK p + 1) * computableGridK p * p.1.1

private def gridSlotBound (D K : ℕ) : ℕ :=
  (K + 1)^2 * D^K

private def gridDeletionDen (p : ComputedTableInput) : ℕ :=
  (p.2.2 + 1) * (gridSlotBound (computableGridD p) (computableGridK p) + 1)

/-- The denominator of the uniform removal threshold. -/
def computableGridGammaDen (p : ComputedTableInput) : ℕ :=
  computableRemovalDen (computableGridK p) (gridDeletionDen p)

private def gridFourierDen (p : ComputedTableInput) : ℕ :=
  let K := computableGridK p
  computableGridGammaDen p * K^K * (16 * (K + 1))

/-- The width of the phase grid. -/
def computableGridH (p : ComputedTableInput) : ℕ :=
  32 * gridFourierDen p + 1

/-- The number of phases, with zero padding allowed in the regularity step. -/
def computableGridDim (p : ComputedTableInput) : ℕ :=
  4 * gridFourierDen p ^ 2

/-- The modulus cutoff for both sparse count and density estimates. -/
def computableGridCutoff (p : ComputedTableInput) : ℕ :=
  computableGridK p * max (gridFourierDen p) (computableGridD p)

private theorem primrec_leftDen : Primrec (fun p : ComputedTableInput => p.1.2 + 1) :=
  Primrec.succ.comp (Primrec.snd.comp Primrec.fst)

private theorem primrec_rightDen : Primrec (fun p : ComputedTableInput => p.2.2 + 1) :=
  Primrec.succ.comp (Primrec.snd.comp Primrec.snd)

theorem primrec_computableGridK : Primrec computableGridK :=
  Primrec.nat_mul.comp (.const 4)
    (Primrec.succ.comp (Primrec.nat_add.comp primrec_leftDen primrec_rightDen))

private theorem primrec_gridStep :
    Primrec (fun p => 2 * (computableGridK p + 1)) :=
  Primrec.nat_mul.comp (.const 2) (Primrec.succ.comp primrec_computableGridK)

theorem primrec_computableGridD : Primrec computableGridD :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp primrec_gridStep primrec_computableGridK)
    primrec_leftDen

theorem primrec_computableGridL : Primrec computableGridL :=
  Primrec.nat_mul.comp primrec_gridStep primrec_leftDen

theorem primrec_computableGridR : Primrec computableGridR :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp primrec_gridStep primrec_computableGridK)
    (Primrec.fst.comp Primrec.fst)

theorem primrec_computableGridGammaDen : Primrec computableGridGammaDen := by
  have hSlots : Primrec (fun p => gridSlotBound (computableGridD p) (computableGridK p)) :=
    Primrec.nat_mul.comp
      (primrec_nat_pow.comp (Primrec.succ.comp primrec_computableGridK) (.const 2))
      (primrec_nat_pow.comp primrec_computableGridD primrec_computableGridK)
  exact primrec_computableRemovalDen.comp primrec_computableGridK
    (Primrec.nat_mul.comp primrec_rightDen (Primrec.succ.comp hSlots))

private theorem primrec_gridFourierDen : Primrec gridFourierDen :=
  Primrec.nat_mul.comp
    (Primrec.nat_mul.comp primrec_computableGridGammaDen
      (primrec_nat_pow.comp primrec_computableGridK primrec_computableGridK))
    (Primrec.nat_mul.comp (.const 16) (Primrec.succ.comp primrec_computableGridK))

theorem primrec_computableGridH : Primrec computableGridH :=
  Primrec.succ.comp (Primrec.nat_mul.comp (.const 32) primrec_gridFourierDen)

theorem primrec_computableGridDim : Primrec computableGridDim :=
  Primrec.nat_mul.comp (.const 4) (primrec_nat_pow.comp primrec_gridFourierDen (.const 2))

theorem primrec_computableGridCutoff : Primrec computableGridCutoff :=
  Primrec.nat_mul.comp primrec_computableGridK
    (Primrec.nat_max.comp primrec_gridFourierDen primrec_computableGridD)

theorem computableGridK_pos (p : ComputedTableInput) : 0 < computableGridK p := by
  unfold computableGridK
  positivity

theorem computableGridD_pos (p : ComputedTableInput) : 0 < computableGridD p := by
  have := computableGridK_pos p
  unfold computableGridD
  positivity

theorem computableGridH_pos (p : ComputedTableInput) : 0 < computableGridH p := by
  unfold computableGridH
  positivity

instance (p : ComputedTableInput) : NeZero (computableGridD p) :=
  ⟨(computableGridD_pos p).ne'⟩

instance (p : ComputedTableInput) : NeZero (computableGridH p) :=
  ⟨(computableGridH_pos p).ne'⟩

private theorem gridDeletionDen_pos (p : ComputedTableInput) : 0 < gridDeletionDen p := by
  unfold gridDeletionDen
  positivity

theorem computableGridGammaDen_pos (p : ComputedTableInput) : 0 < computableGridGammaDen p :=
  computableRemovalDen_pos _ (gridDeletionDen_pos p)

private theorem gridFourierDen_pos (p : ComputedTableInput) : 0 < gridFourierDen p := by
  have := computableGridK_pos p
  have := computableGridGammaDen_pos p
  unfold gridFourierDen
  positivity

theorem computableGridCutoff_pos (p : ComputedTableInput) : 0 < computableGridCutoff p :=
  Nat.mul_pos (computableGridK_pos p) ((gridFourierDen_pos p).trans_le (le_max_left _ _))

private theorem sum_gridPatterns_le {D K : ℕ} (hD : 0 < D) :
    (∑ p : gridPatterns D K, p.val.1) ≤ gridSlotBound D K := by
  classical
  rw [Finset.sum_coe_sort]
  unfold gridPatterns
  rw [Finset.sum_sigma]
  calc
    _ ≤ ∑ k ∈ Finset.Icc 3 K, k * D^k := by
      apply Finset.sum_le_sum
      intro k _
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hcard := Finset.card_filter_le (s := (Finset.univ : Finset (Fin k → Fin D)))
        (p := ListedArcs)
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hcard
      exact Nat.mul_le_mul_left _ hcard
    _ ≤ ∑ _k ∈ Finset.Icc 3 K, (K + 1) * D^K := by
      apply Finset.sum_le_sum
      intro k hk
      have hkK := (Finset.mem_Icc.mp hk).2
      exact Nat.mul_le_mul (hkK.trans (Nat.le_succ K)) (Nat.pow_le_pow_right hD hkK)
    _ ≤ ∑ _k ∈ Finset.range (K + 1), (K + 1) * D^K := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (show Finset.Icc 3 K ⊆ Finset.range (K + 1) from
          fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
      exact fun _ _ _ => Nat.zero_le _
    _ = gridSlotBound D K := by simp [gridSlotBound, pow_two, mul_assoc]

set_option maxHeartbeats 500000 in
/-- The explicit parameters give the uniform sparse-mask cover and the
converse mask density bound for every modulus above the computed cutoff. -/
theorem computable_uniform_grid_masks (p : ComputedTableInput)
    (hc0 : 0 < p.1.decode) (hc1 : p.1.decode < 1) (hδ : 0 < p.2.decode) :
    let D := computableGridD p
    let H := computableGridH p
    let d := computableGridDim p
    let K := computableGridK p
    let l := computableGridL p
    let r := computableGridR p
    let γ : ℝ := 1 / (computableGridGammaDen p : ℝ)
    let N := computableGridCutoff p
    let c := p.1.decode
    let δ : ℝ := p.2.decode
    0 < γ ∧ 0 < N ∧
    (∀ (n : ℕ) [NeZero n], N ≤ n →
      ∃ (ξ : Fin d → ZMod n) (M : Finset ((Fin D × Bool) × (Fin d → Fin H × Bool))),
        AdmissibleGridMask l r M ∧
        (maximumSize c n : ℝ) / n ≤ (gridMaskPoints ξ M).card / (n : ℝ) + δ ∧
        ∀ k, 3 ≤ k → k ≤ K → ∀ j : Fin k → Fin D, ListedArcs j →
          ((zeroSumTuples fun i => gridMaskCell (gridMaskPoints ξ M) (j i)).card : ℝ) /
            (n : ℝ) ^ (k - 1) ≤ γ / 4) ∧
    ∀ (n : ℕ) [NeZero n], N ≤ n → ∀ (ξ : Fin d → ZMod n)
      (M : Finset ((Fin D × Bool) × (Fin d → Fin H × Bool))), AdmissibleGridMask l r M →
      (∀ k, 3 ≤ k → k ≤ K → ∀ j : Fin k → Fin D, ListedArcs j →
        ((zeroSumTuples fun i => gridMaskCell (gridMaskPoints ξ M) (j i)).card : ℝ) /
          (n : ℝ) ^ (k - 1) < γ) →
      (gridMaskPoints ξ M).card / (n : ℝ) ≤ (maximumSize c n : ℝ) / n + δ := by
  classical
  dsimp only
  let D := computableGridD p
  let H := computableGridH p
  let K := computableGridK p
  let U := computableGridGammaDen p
  let V := gridFourierDen p
  let N := computableGridCutoff p
  let c := p.1.decode
  let δ : ℝ := p.2.decode
  let γ : ℝ := 1 / (U : ℝ)
  let a : ℚ := 1 / (K : ℚ)
  let θ : ℝ := 1 / (K : ℝ)
  have hK := computableGridK_pos p
  have hKq : (0 : ℚ) < K := Nat.cast_pos.mpr hK
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hVr : (0 : ℝ) < V := Nat.cast_pos.mpr (gridFourierDen_pos p)
  have hUr : (0 : ℝ) < U := Nat.cast_pos.mpr (computableGridGammaDen_pos p)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ1 : θ ≤ 1 :=
    (div_le_one hKr).mpr (by exact_mod_cast hK)
  have haθ : (a : ℝ) = θ := by simp [a, θ]
  have hcnum : 1 ≤ p.1.1 := by
    by_contra! h
    have hz : p.1.1 = 0 := by omega
    simp [NonnegRatCode.decode, hz] at hc0
  have hδnum : 1 ≤ p.2.1 := by
    by_contra! h
    have hz : p.2.1 = 0 := by omega
    simp [NonnegRatCode.decode, hz] at hδ
  have hac : a < c := by
    change 1 / (K : ℚ) < (p.1.1 : ℚ) / ((p.1.2 : ℚ) + 1)
    calc
      1 / (K : ℚ) < 1 / ((p.1.2 : ℚ) + 1) := by
        apply one_div_lt_one_div_of_lt (by positivity)
        exact_mod_cast (show p.1.2 + 1 < K by unfold K computableGridK; omega)
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hcnum) (by positivity)
  have hδunit : 1 / ((p.2.2 : ℝ) + 1) ≤ δ := by
    rw [show δ = (p.2.1 : ℝ) / ((p.2.2 : ℝ) + 1) by simp [δ, NonnegRatCode.decode]]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hδnum) (by positivity)
  have hmargin : 3 * θ ≤ δ := by
    apply le_trans _ hδunit
    change 3 * (1 / (K : ℝ)) ≤ _
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hKr (by positivity), one_mul]
    exact_mod_cast (show 3 * (p.2.2 + 1) ≤ K by unfold K computableGridK; omega)
  have hfloor : ⌊1 / a⌋₊ = K := by
    change ⌊1 / (1 / (K : ℚ))⌋₊ = K
    rw [one_div_one_div, Nat.floor_natCast]
  have hfine : K < D := by
    have hprod : 2 ≤ 2 * (K + 1) * (p.1.2 + 1) :=
      (Nat.le_mul_of_pos_right 2 (Nat.succ_pos K)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    calc
      K < 2 * K := by omega
      _ ≤ (2 * (K + 1) * (p.1.2 + 1)) * K := Nat.mul_le_mul_right _ hprod
      _ = D := by unfold D computableGridD; change _ = 2 * (K + 1) * K * (p.1.2 + 1); ring
  have heven : 2 ∣ D := by
    unfold D computableGridD
    exact ((dvd_mul_right 2 _).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have hl : (computableGridL p : ℚ) = a * D := by
    unfold computableGridL a D computableGridD
    push_cast
    change 2 * ((K : ℚ) + 1) * (p.1.2 + 1) =
      1 / (K : ℚ) * (2 * ((K : ℚ) + 1) * K * (p.1.2 + 1))
    field_simp
  have hr : (computableGridR p : ℚ) = c * D := by
    unfold computableGridR c NonnegRatCode.decode D computableGridD
    push_cast
    field_simp
  have hscale : γ * θ ^ K = 1 / ((U : ℝ) * (K : ℝ)^K) := by
    dsimp only [γ, θ]
    rw [div_pow, one_pow, div_mul_div_comm, one_mul]
  have hFourier : maskFourierTolerance K θ γ = 1 / (V : ℝ) := by
    rw [maskFourierTolerance, hscale, div_div]
    simp [V, gridFourierDen, U, K]
  have hdim : ⌈4 / (maskFourierTolerance K θ γ) ^ 2⌉₊ = computableGridDim p := by
    rw [hFourier, div_pow, one_pow, div_div_eq_mul_div, div_one]
    exact_mod_cast Nat.ceil_natCast (R := ℝ) (4 * V ^ 2)
  have hgrid (n : ℕ) [NeZero n] (r x : ZMod n) :
      ‖ZMod.stdAddChar (-(x * r)) -
          conj (circleGridCenter H (circleGridLabel H (ZMod.toAddCircle (r * x))))‖ ≤
        maskFourierTolerance K θ γ / 4 := by
    have hH : (0 : ℝ) < H := Nat.cast_pos.mpr (computableGridH_pos p)
    have hHv : 32 * (V : ℝ) ≤ H := by
      exact_mod_cast (show 32 * V ≤ H by unfold H computableGridH; exact Nat.le_succ _)
    refine (norm_character_sub_circleGridCenter_lt H r x).le.trans ?_
    rw [hFourier, div_div, div_le_div_iff₀ hH (mul_pos hVr (by norm_num)), one_mul]
    calc
      2 * Real.pi * ((V : ℝ) * 4) ≤ 2 * 4 * ((V : ℝ) * 4) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left Real.pi_lt_four.le (by norm_num)) (mul_nonneg hVr.le (by norm_num))
      _ ≤ H := by linarith
  have hNf (n : ℕ) (hn : N ≤ n) (k : ℕ) (hk : k ≤ K) :
      θ⁻¹ ^ k * ((k.choose 2 : ℝ) / n + k * maskFourierTolerance K θ γ) ≤ γ / 8 := by
    apply mask_count_cutoff K hθ hθ1 hγ ((computableGridCutoff_pos p).trans_le hn) _ hk
    rw [hscale, div_div_eq_mul_div, div_one]
    have hchoose : (K.choose 2 : ℝ) ≤ (K : ℝ) * ((K : ℝ) + 1) := by
      calc
        _ ≤ (K : ℝ)^2 := by exact_mod_cast Nat.choose_le_pow K 2
        _ ≤ _ := by rw [pow_two]; gcongr; linarith
    have hnV : K * V ≤ n := (Nat.mul_le_mul_left K (le_max_left _ _)).trans hn
    calc
      16 * (K.choose 2 : ℝ) * ((U : ℝ) * (K : ℝ)^K) ≤
          16 * ((K : ℝ) * ((K : ℝ) + 1)) * ((U : ℝ) * (K : ℝ)^K) := by gcongr
      _ = (K : ℝ) * V := by simp [V, gridFourierDen, K, U]; ring
      _ ≤ n := by exact_mod_cast hnV
  have hNd (n : ℕ) (hn : N ≤ n) (A B : ℕ)
      (htrim : maximumSize c n ≤ A + ⌊a * n⌋₊ + D) (hmass : (A : ℝ) ≤ B + θ * n) :
      (maximumSize c n : ℝ) / n ≤ B / n + δ := by
    have hnpos := (computableGridCutoff_pos p).trans_le hn
    have hnreal : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
    have hnD : K * D ≤ n := (Nat.mul_le_mul_left K (le_max_right _ _)).trans hn
    have hδD : (D : ℝ) / n ≤ θ := by
      change (D : ℝ) / n ≤ 1 / (K : ℝ)
      rw [div_le_div_iff₀ hnreal hKr, one_mul, mul_comm]
      exact_mod_cast hnD
    apply maximumSize_div_le_rounded_mask hnpos ha.le htrim (β := 0)
    · simpa using hmass
    · linarith
  have hcover := sparse_grid_masks_of_bounds (N := N) (H := H) (d := computableGridDim p)
    ha hac hc1 heven (by simpa only [hfloor] using hfine) hl hr hθ hγ
    (by simpa only [hfloor] using hdim) (by simpa only [hfloor] using hgrid)
    (by simpa only [hfloor] using hNf) hNd
  simp only [hfloor] at hcover
  let W := gridDeletionDen p
  have hW := gridDeletionDen_pos p
  have hWr : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  have hslots : ((∑ p : gridPatterns D ⌊1 / a⌋₊, p.val.1 : ℕ) : ℝ) *
      (1 / (W : ℝ)) ≤ δ := by
    rw [hfloor, mul_one_div]
    apply le_trans _ hδunit
    rw [div_le_div_iff₀ hWr (by positivity), one_mul]
    have hs := sum_gridPatterns_le (K := K) (computableGridD_pos p)
    exact_mod_cast (show (∑ p : gridPatterns D K, p.val.1) * (p.2.2 + 1) ≤ W by
      apply (Nat.mul_le_mul_right _ (hs.trans (Nat.le_succ _))).trans
      unfold W gridDeletionDen
      exact (Nat.mul_comm ..).le)
  have hrepair := gridMask_repair_of_budget ha hc0.le hc1 (by simpa only [hfloor] using hfine) hl hr
    (one_div_pos.mpr hWr) hslots (γ := γ) (by
      intro k hk hK n _ A hsmall
      have : NeZero k := ⟨by omega⟩
      have hsmall' : ((zeroSumTuples A).card : ℝ) <
          1 / (computableRemovalDen K W : ℝ) * (Fintype.card (ZMod n) : ℝ) ^ (k - 1) := by
        simpa only [ZMod.card, γ, U, computableGridGammaDen, K, W] using hsmall
      obtain ⟨E, hE, hclean⟩ := arithmetic_removal_computable hW hk (hK.trans_eq hfloor) A hsmall'
      exact ⟨E, fun i => by simpa only [ZMod.card] using hE i, hclean⟩)
  rw [hfloor] at hrepair
  refine ⟨hγ, computableGridCutoff_pos p, ?_, ?_⟩
  · intro n _ hn
    obtain ⟨ξ, M, hM, hsize, hcounts⟩ := hcover n hn
    refine ⟨ξ, M, hM, hsize, fun k hk hK j hj => (hcounts k hk hK j hj).trans ?_⟩
    linarith only [hγ]
  · intro n _ _ ξ M hM hcounts
    obtain ⟨S, _, _, hmax, hsize⟩ := hrepair n (gridMaskPoints ξ M)
      (fun _ => gridMaskPoints_selected hM ξ) (fun _ => gridMaskPoints_neg_free hM ξ) hcounts
    exact hsize.trans (add_le_add_left (div_le_div_of_nonneg_right (by exact_mod_cast hmax)
      (Nat.cast_nonneg n)) _)

end Erdos361
