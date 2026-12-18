module

public import Erdos361.Exact.OuterSparseData
import Erdos361.Exact.OuterSparseCoupledLimit
import Erdos361.Exact.OuterSparseScalarGap
import Erdos361.Exact.OuterSparseScalarTrim
import Erdos361.UpperBound.Outer.Bands.CoupledRows
import Erdos361.UpperBound.Outer.Bands.ScalarGeometry
import Erdos361.UpperBound.Outer.LowBands.Physical
import Erdos361.UpperBound.Outer.LowBands.Quotient
import Mathlib.Tactic.Positivity

/-!
# Sparse quotients in the scalar bands

The two scalar covers have a common upper bound strictly below
the baseline. Choose a fixed correction cutoff for this gap.
Every larger quotient then contradicts the diverging cover, and
the fixed cover rules out all but the exceptional smaller ranks.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Certificates.BandsScalar

/-- The scalar covers leave at most four projected classes.
An order supporting four classes is at most ten thirds of the band index. -/
theorem outer_sparse_scalar {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {k : ℕ} (D : OuterProfileData U S P a s k)
    (hk : 18 ≤ k) (hu : k ≤ 132) (ha : ¬ OuterLargeScale k a s)
    (hsp : ∀ᶠ n in U, SparsePhases (S n) n (leastPositive (S n)) ⌊s * n⌋₊ (2 * k - 2)) :
    ∀ᶠ n in U, OuterExceptional (S n) n s k := by
  obtain ⟨W⟩ := scalarBandWitness hk (by omega)
  have hlarge := outer_scalar_gap (by omega : 2 ≤ k) W W.divergingMem
  have hfixed := outer_scalar_gap (by omega : 2 ≤ k) W W.fixedLargeMem
  rw [W.divergingCap, W.divergingStrip] at hlarge
  rw [W.fixedLargeStrip] at hfixed
  have hlt : ∀ᶠ B in 𝓝[<] (bandBaseline k), B < bandBaseline k := self_mem_nhdsWithin
  obtain ⟨B, hB, hl, hf⟩ :=
    (hlt.and ((hlarge.and hfixed).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨M, hM, hmass⟩ := outer_coupled_limit D hB
  have hM₀ : 1 ≤ M := (by decide : 1 ≤ 2 * 1000 * Certificates.BandsCoupled.ownBound).trans hM
  have htrim (b : Branch) (hb : b ∈ W.branches) :=
    D.hP.scale.eventually (gt_mem_nhds (outer_scalar_trim hk ha W b hb))
  filter_upwards [D.hP.le_atTop (eventually_gt_atTop 0), D.hx, D.hP.omits, D.hd, hsp, hmass,
    htrim W.diverging W.divergingMem, htrim W.fixedLarge W.fixedLargeMem]
    with n hn hx hmiss hdiv hsparse hsum htl htf
  let x := leastPositive (S n)
  let E := ⌊min s (bandJoin k) * n⌋₊
  let E₀ := ⌊s * n⌋₊
  have hxS : x ∈ S n := leastPositive_mem hx
  have hmin (y : ℕ) (hy : y ∈ S n) (hy₀ : 0 < y) : x ≤ y := Nat.sInf_le ⟨hy₀, hy⟩
  have hx₀ : 0 < (x : ℝ) / n := div_pos (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hn)
  have hk₀ : 0 < k := by omega
  have hE : E ≤ ⌊bandJoin k * n⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n))
  have hE₀ : E ≤ E₀ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n))
  obtain ⟨d, hdx, hdn, hd, hj, hr⟩ := exists_pureRowRank hmiss hxS hx hk₀
    (topWord_budget hk₀ hn hx (D.ha.trans D.hs) D.hu.le)
  have hP (h : ℕ) : 0 ≤ profileSmall W.profile h := by
    unfold profileSmall real
    exact_mod_cast (W.profile.atArity h).1.val_nonneg
  have hL := (W.branchTrace W.diverging W.divergingMem).largeFloor
  have hmodel {cap strip : ℝ} := scalarRowModel_of_physical (cap := cap) (strip := strip)
    hk₀ hn hx hxS hmin hmiss hM₀ hE hE₀ hsparse hP hL
    (fun _ _ _ hh hd₀ hn' hd' hj' hr' => (W.ownRanks hh hdiv hn' hd₀ hj' hr').1 hd')
    (fun _ _ _ hh hd₀ hn' hd' hj' hr' => (W.ownRanks hh hdiv hn' hd₀ hj' hr').2 hd')
  rcases le_or_gt M d with hdM | hdM
  · obtain ⟨hcap, hstrip⟩ := scalar_top_caps_of_large hk₀ hn hx hxS hmin hM₀ hdx hdM hE₀ hE hj hr
    exact (hsum.not_gt (hl _ _ hx₀ htl.le (hmodel (by positivity) (by norm_num) hcap hstrip))).elim
  refine ⟨d, hd, hdx, hdn, ?_⟩
  dsimp only
  rw [← image_cast_rowResidues hdx, ← projectedBandRow_eq_image]
  by_contra hbad
  let j := (projectedBandRow (S n) x E₀ d).card
  change k * (j - 1) + 2 ≤ d at hr
  change ¬ (j ≤ 2 ∨ k * (j - 1) + 2 ≤ d ∧ (j = 3 ∨ j = 4 ∧ 3 * d ≤ 10 * k)) at hbad
  have hratio := W.fixedLargeRank hdiv hdn hd (show 4 ≤ j by omega) (by omega) hr
  obtain ⟨hcap, hstrip⟩ := scalar_top_caps_of_fixed hn hx hxS hmin hd hdx hdM.le hE₀ hE hratio
  have hC : 0 ≤ real W.fixedLarge.cap := by
    unfold real
    exact_mod_cast W.fixedLarge.cap.val_nonneg
  exact hsum.not_gt (hf _ _ hx₀ htf.le (hmodel hC hC
    (fun i => (hcap i).trans (le_add_of_nonneg_right (by positivity))) hstrip))

end Erdos361.Reciprocal
