module

public import Erdos361.Exact.OuterSparseData
import Erdos361.Exact.OuterSparseCoupledCells
import Erdos361.Exact.OuterSparseCoupledLimit
import Erdos361.Exact.OuterSparseCoupledStair
import Erdos361.Exact.OuterSparseCoupledStairStarts
import Erdos361.Exact.OuterSparseCoupledTop
import Erdos361.UpperBound.Outer.Bands.CoupledBands
import Erdos361.UpperBound.Outer.LowBands.Physical
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sparse quotients in the coupled bands

The strict bounds for the initial staircases and all later cells
give a common upper bound below the baseline for every listed top.
The corrected physical rows eventually exceed this bound, so the
top projection must have an exceptional quotient.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Certificates Certificates.BandsCoupled
open Certificates.BandsScalar (real)

/-- The trim is above the quadratic threshold at the join, and
every top has a passing branch with its start on the grid. -/
private theorem outer_coupled_certificates {k : ℕ} (hk : 10 ≤ k) (hu : k ≤ 17) :
    ∃ (m : ℕ) (A : NQ), 0 < m ∧ (Finset.Icc 1 (k + 1)).lcm id = m ∧
      (bandJoin k + bandBaseline k) ^ 2 - bandBaseline k < real A ^ 2 ∧
      ∀ tp ∈ topSpecs m k, ∃ b, branchOK m k A tp b = true ∧ b.start.den ∣ grid := by
  interval_cases k
  · exact ⟨_, _, by decide, by decide +kernel,
      by rw [real_eq]; norm_num [NQ.den, bandJoin, bandBaseline], band10_branches_strict⟩
  · exact ⟨_, _, by decide, by decide +kernel,
      by rw [real_eq]; norm_num [NQ.den, bandJoin, bandBaseline], band11_branches_strict⟩
  · exact ⟨_, _, by decide, by decide +kernel,
      by rw [real_eq]; norm_num [NQ.den, bandJoin, bandBaseline], band12_branches_strict⟩
  · exact ⟨_, _, by decide, by decide +kernel,
      by rw [real_eq]; norm_num [NQ.den, bandJoin, bandBaseline], band13_branches_strict⟩
  · exact ⟨_, _, by decide, by decide +kernel,
      by rw [real_eq]; norm_num [NQ.den, bandJoin, bandBaseline], band14_branches_strict⟩
  · exact ⟨_, _, by decide, by decide +kernel,
      by rw [real_eq]; norm_num [NQ.den, bandJoin, bandBaseline], band15_branches_strict⟩
  · exact ⟨_, _, by decide, by decide +kernel,
      by rw [real_eq]; norm_num [NQ.den, bandJoin, bandBaseline], band16_branches_strict⟩
  · exact ⟨_, _, by decide, by decide +kernel,
      by rw [real_eq]; norm_num [NQ.den, bandJoin, bandBaseline], band17_branches_strict⟩

/-- For each branch the staircase covers its starting point and
the chain covers the rest of the interval up to the trim. -/
private theorem outer_branch_margin {m k : ℕ} (hk : 10 ≤ k) (hu : k ≤ 17)
    {A : NQ} {tp : Spec} {b : Branch} (hb : branchOK m k A tp b = true)
    (hden : b.start.den ∣ grid) :
    ∀ᶠ B : ℝ in 𝓝 (bandBaseline k), ∀ {alt : NQ → Spec} {a : ℝ} {mass : ℕ → ℝ},
      CoupledModel m k tp alt a mass → 0 < a → a ≤ real A →
      ∑ i ∈ Finset.range ⌊bandJoin k / a⌋₊, mass i ≤ B := by
  simp only [branchOK, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨ht, has⟩, hint⟩, hcells⟩ := hb
  have hstair := outer_integral_margin hk hu ht has hint hden
  unfold cellsOK at hcells
  have hchain := outer_chain_margin (by omega : 2 ≤ k) hcells
  filter_upwards [hstair, hchain] with B hs hc
  intro alt a mass hmodel ha hA
  rcases le_or_gt a (real b.start) with h | h
  · exact hs hmodel ha h
  · exact hc (fun vs hvs => branchViews_realized (by omega) ht has hmodel.alt_mem hvs)
      hmodel ha hA h

/-- With the large-scale case excluded, every competitive sparse
prefix on bands ten through seventeen has an exceptional quotient. -/
theorem outer_sparse_coupled {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {k : ℕ} (D : OuterProfileData U S P a s k)
    (hk : 10 ≤ k) (hu : k ≤ 17) (ha : ¬ OuterLargeScale k a s)
    (hsp : ∀ᶠ n in U, SparsePhases (S n) n (leastPositive (S n)) ⌊s * n⌋₊ (2 * k - 2)) :
    ∀ᶠ n in U, OuterExceptional (S n) n s k := by
  obtain ⟨m, A, hm, hlcm, hA, hbr⟩ := outer_coupled_certificates hk hu
  have htrim : a < real A := by
    have hq := (bandTrimQuadratic_le_join hk D.hl.le D.hu.le).trans_lt hA
    by_contra! h
    exact ha (Or.inr (Or.inl ⟨hk, hq.le.trans (pow_le_pow_left₀ (real_nonneg A) h 2)⟩))
  have hall : ∀ᶠ B : ℝ in 𝓝 (bandBaseline k), ∀ tp ∈ topSpecs m k,
      ∀ {alt : NQ → Spec} {x : ℝ} {mass : ℕ → ℝ},
        CoupledModel m k tp alt x mass → 0 < x → x ≤ real A →
        ∑ i ∈ Finset.range ⌊bandJoin k / x⌋₊, mass i ≤ B := by
    apply (eventually_all_finite (List.finite_toSet (topSpecs m k))).mpr
    intro tp htp
    obtain ⟨b, hb, hden⟩ := hbr tp htp
    exact outer_branch_margin hk hu hb hden
  have hlt : ∀ᶠ B in 𝓝[<] (bandBaseline k), B < bandBaseline k := self_mem_nhdsWithin
  obtain ⟨B, hB, hbound⟩ := (hlt.and (hall.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨d, hd, hmass⟩ := outer_coupled_limit D hB
  filter_upwards [D.hP.le_atTop (eventually_gt_atTop 0), D.hx, D.hP.omits, D.hd, hsp,
    hmass, D.hP.scale.eventually (gt_mem_nhds htrim)] with n hn hx hmiss hdiv hsparse hsum hscale
  by_contra hno
  obtain ⟨tp, htp, alt, hmodel⟩ :=
    outer_coupled_model hk hu D.hl.le D.hu.le hn hmiss (leastPositive_mem hx) hx
      (fun _ hy hy₀ => Nat.sInf_le ⟨hy₀, hy⟩) hdiv hm (lcm_dvd_of_forall_dvd hlcm hdiv)
      hd hsparse hno
  have hpos := div_pos (Nat.cast_pos.mpr hx : (0 : ℝ) < _) (Nat.cast_pos.mpr hn)
  exact hsum.not_ge (hbound tp htp hmodel hpos hscale.le)

end Erdos361.Reciprocal
