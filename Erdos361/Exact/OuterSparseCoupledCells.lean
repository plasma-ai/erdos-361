module

public import Erdos361.Certificates.BandsCoupled.CellSound
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Strict bounds for the coupled cells on bands ten through seventeen

The bound checked at a cell depends only on the cell and its view.
It therefore works for every spacing in that cell and every realized
model, uniformly for bounds close enough to the baseline.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Certificates Certificates.BandsCoupled
open Certificates.BandsScalar (top real le_real real_top real_baseline)

/-- Retain the value actually tested by the cell. The mixed case
replaces two of the nonterminal row costs by a single word cost. -/
private theorem outer_cell_margin {m k : ℕ} (hk : 2 ≤ k) {tp : Spec} {v : View}
    {lo : NQ} {c : Cell} (hrows : 0 < c.rows)
    (hc : cellBoundOK m (halfBound k) k tp v (lowHeight k) lo c = true) :
    ∀ᶠ B : ℝ in 𝓝 (bandBaseline k), ∀ {alt : NQ → Spec} {a : ℝ} {mass : ℕ → ℝ},
      Realized m k tp alt v → CoupledModel m k tp alt a mass → 0 < a →
      real lo ≤ a → a ≤ real c.hi → ⌊bandJoin k / a⌋₊ = c.rows →
      ∑ i ∈ Finset.range ⌊bandJoin k / a⌋₊, mass i ≤ B := by
  let R := rowValue v (lowHeight k) (top k) lo
  let base := rowsSum v (lowHeight k) (top k) lo (c.rows - 1)
  let cost := match c.word with
    | [] => base
    | w :: _ => base - R w.first - R w.second + w.bound
  let last := lastBound v (lowHeight k) (top k) lo c.hi c.rows
  have htest : real ((c.hi.mul (gq cost)).add last) < bandBaseline k := by
    rw [← real_baseline]
    apply lt_real
    unfold cellBoundOK at hc
    rcases hw : c.word with _ | ⟨w, ws⟩
    · simpa only [hw, cost, R, base, last, Nat.sub_eq] using hc
    · simp only [hw, Nat.sub_eq, Nat.add_eq, Bool.and_eq_true] at hc
      simpa only [cost, hw, R, base, last] using hc.2
  filter_upwards [lt_mem_nhds htest] with B hB
  intro alt a mass hv hmodel ha hlo hhi hM
  have hg : (0 : ℝ) < grid := by exact_mod_cast grid_pos
  have hlast := lastBound_sound hk hv hmodel ha hlo hhi (hM ▸ hrows)
  rw [hM] at hlast
  have hsplit : ∑ i ∈ Finset.range ⌊bandJoin k / a⌋₊, mass i =
      ∑ i ∈ Finset.range (c.rows - 1), mass i + mass (c.rows - 1) := by
    rw [hM, ← Finset.sum_range_succ, Nat.sub_add_cancel hrows]
  have hrange : ∀ i ∈ Finset.range (c.rows - 1), i < ⌊bandJoin k / a⌋₊ := fun i hi => by
    have := Finset.mem_range.mp hi
    omega
  have hbase : base = ∑ i ∈ Finset.range (c.rows - 1), R i := by
    unfold base rowsSum R
    rw [sumNat_eq, sum_map_range]
  have hcost : ∑ i ∈ Finset.range (c.rows - 1), mass i ≤ a * (cost : ℝ) / grid := by
    unfold cost
    rcases hw : c.word with _ | ⟨w, ws⟩
    · rw [hbase]
      exact sum_le_rowValues hk hv hmodel ha hlo hrange
    · unfold cellBoundOK at hc
      simp only [hw, Nat.sub_eq, Nat.add_eq, Bool.and_eq_true] at hc
      have hwok := hc.1
      rw [← hM] at hwok
      obtain ⟨h12, h2M, hpair⟩ := word_sound hk hv hmodel ha hlo hwok
      let S := Finset.range (c.rows - 1)
      have m₁ : w.first ∈ S := Finset.mem_range.mpr (by omega)
      have m₂ : w.second ∈ S.erase w.first :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      let T := (S.erase w.first).erase w.second
      have hR : ∑ i ∈ S, R i = R w.first + (R w.second + ∑ i ∈ T, R i) := by
        rw [Finset.add_sum_erase _ _ m₂, Finset.add_sum_erase _ _ m₁]
      have hmass : ∑ i ∈ S, mass i = mass w.first + (mass w.second + ∑ i ∈ T, mass i) := by
        rw [Finset.add_sum_erase _ _ m₂, Finset.add_sum_erase _ _ m₁]
      have hT : ∀ i ∈ T, i < ⌊bandJoin k / a⌋₊ := fun i hi =>
        hrange i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      have hrest : ∑ i ∈ T, mass i ≤ a * ((∑ i ∈ T, R i : ℕ) : ℝ) / grid :=
        sum_le_rowValues hk hv hmodel ha hlo hT
      have hnat : base - R w.first - R w.second + w.bound = ∑ i ∈ T, R i + w.bound := by
        rw [hbase, hR]
        omega
      change ∑ i ∈ S, mass i ≤ a * ((base - R w.first - R w.second + w.bound : ℕ) : ℝ) / grid
      rw [hmass, hnat, Nat.cast_add, mul_add, add_div]
      linarith
  have hup : a * (cost : ℝ) / grid ≤ real c.hi * ((cost : ℝ) / grid) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hhi (by positivity)
  rw [real_add, real_mul, real_gq] at hB
  rw [hsplit]
  exact (add_le_add (hcost.trans hup) hlast).trans hB.le

/-- A finite chain and its finite lists of views share a neighborhood
of the baseline on which all their bounds hold. -/
theorem outer_chain_margin {m k : ℕ} (hk : 2 ≤ k) {tp : Spec} {views : List (List View)}
    {A lo : NQ} {cs : List Cell}
    (hc : chainOK m (halfBound k) k tp views (lowHeight k) A lo cs = true) :
    ∀ᶠ B : ℝ in 𝓝 (bandBaseline k), ∀ {alt : NQ → Spec} {a : ℝ} {mass : ℕ → ℝ},
      (∀ vs ∈ views, ∃ v ∈ vs, Realized m k tp alt v) →
      CoupledModel m k tp alt a mass → 0 < a → a ≤ real A → real lo < a →
      ∑ i ∈ Finset.range ⌊bandJoin k / a⌋₊, mass i ≤ B := by
  induction cs generalizing lo with
  | nil =>
    have h := le_real (show A.le lo = true from hc)
    exact Eventually.of_forall fun _ _ _ _ _ _ _ hA hlo => (hlo.not_ge (hA.trans h)).elim
  | cons c cs ih =>
    simp only [chainOK, Bool.and_eq_true, Nat.blt_eq] at hc
    obtain ⟨⟨⟨⟨⟨-, hrows⟩, hup⟩, hdown⟩, hmatch⟩, hrest⟩ := hc
    rcases hvs : views[c.anchor]? with _ | vs
    · rw [hvs] at hmatch
      cases hmatch
    rw [hvs] at hmatch
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true] at hmatch
    have hfirst : ∀ᶠ B : ℝ in 𝓝 (bandBaseline k), ∀ v ∈ vs,
        ∀ {alt : NQ → Spec} {a : ℝ} {mass : ℕ → ℝ},
          Realized m k tp alt v → CoupledModel m k tp alt a mass → 0 < a →
          real lo ≤ a → a ≤ real c.hi → ⌊bandJoin k / a⌋₊ = c.rows →
          ∑ i ∈ Finset.range ⌊bandJoin k / a⌋₊, mass i ≤ B :=
      (eventually_all_finite (List.finite_toSet vs)).mpr fun v hv =>
        outer_cell_margin hk hrows (hmatch.2 v hv)
    filter_upwards [hfirst, ih hrest] with B hfirst hrest
    intro alt a mass hviews hmodel ha hA hlo
    rcases le_or_gt a (real c.hi) with hhi | hhi
    · obtain ⟨v, hv, hreal⟩ := hviews vs (List.mem_of_getElem? hvs)
      refine hfirst v hv hreal hmodel ha hlo.le hhi ?_
      have hs : 0 ≤ bandJoin k := by unfold bandJoin bandBaseline; positivity
      have hup' := le_real hup
      have hdown' := le_real hdown
      rw [real_nsmul, real_top] at hup' hdown'
      rw [Nat.floor_eq_iff (div_nonneg hs ha.le), le_div_iff₀ ha, div_lt_iff₀ ha]
      have hr : (0 : ℝ) ≤ c.rows := Nat.cast_nonneg _
      constructor
      · nlinarith
      · push_cast at hdown'
        nlinarith
    · exact hrest hviews hmodel ha hA hhi

end Erdos361.Reciprocal
