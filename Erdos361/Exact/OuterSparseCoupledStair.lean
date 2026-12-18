module

public import Erdos361.Certificates.BandsCoupled.StairSound
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.IntervalCases

/-!
# A uniform strict bound on the initial staircase

In the unreduced literal, the two grid denominators and the
starting denominator have product dividing the cube of the grid.
The baseline has numerator one and its denominator does not divide
that cube. The finite set of anchor alternatives therefore leaves
a common neighborhood of the baseline.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Certificates Certificates.BandsCoupled
open Certificates.BandsScalar (top baseline real real_baseline)

private theorem outer_grid_lt {k : ℕ} (hk : 10 ≤ k) (hu : k ≤ 17) {x : NQ}
    (hden : x.den ∣ grid * (grid * grid)) (h : x.le (baseline k) = true) :
    real x < bandBaseline k := by
  have hgap : ¬ (baseline k).den ∣ grid * (grid * grid) := by
    interval_cases k <;> decide +kernel
  rw [← real_baseline]
  apply lt_real
  rw [NQ.le, Nat.ble_eq] at h
  rw [NQ.lt, Nat.blt_eq]
  refine lt_of_le_of_ne h ?_
  intro he
  change x.num * (baseline k).den = 1 * x.den at he
  rw [one_mul] at he
  exact hgap ((show (baseline k).den ∣ x.den from
    ⟨x.num, he.symm.trans (Nat.mul_comm _ _)⟩).trans hden)

private def outerStairTotal (k : ℕ) (v : View) (start : NQ) (taus : List NQ) : NQ :=
  let s := top k
  let low := lowHeight k
  let v₀ := pieceValue v low s
  let r := stairWalk v low s s v₀ taus
  (gq (Nat.add (gridUp (s.mul (gq r.1))) r.2.1)).add (start.mul (gq (Nat.sub v₀ r.1)))

private theorem outer_stair_lt {k : ℕ} (hk : 10 ≤ k) (hu : k ≤ 17) {v : View}
    {start : NQ} {taus : List NQ} (hden : start.den ∣ grid)
    (h : stairOK v (lowHeight k) (top k) (baseline k) start taus = true) :
    real (outerStairTotal k v start taus) < bandBaseline k := by
  simp only [stairOK, Bool.and_eq_true] at h
  refine outer_grid_lt hk hu ?_ h.2
  dsimp only [outerStairTotal]
  rw [NQ.den_add, NQ.den_mul]
  exact Nat.mul_dvd_mul_left grid (Nat.mul_dvd_mul_right hden grid)

private theorem outer_stair_bound {m k : ℕ} (hk : 10 ≤ k) {tp : Spec} {alt : NQ → Spec}
    {v : View} (hv : Realized m k tp alt v) {a : ℝ} {mass : ℕ → ℝ}
    (hmodel : CoupledModel m k tp alt a mass) (ha : 0 < a) {start : NQ}
    (hstart : a ≤ real start) {taus : List NQ}
    (h : stairOK v (lowHeight k) (top k) (baseline k) start taus = true) :
    ∑ i ∈ Finset.range ⌊bandJoin k / a⌋₊, mass i ≤ real (outerStairTotal k v start taus) := by
  apply stairOK_sound (by omega) hv hmodel ha hstart (taus := taus)
  simp only [stairOK, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, (NQ.le_iff _ _).mpr le_rfl⟩

/-- The initial staircase bounds every model uniformly for all
budgets sufficiently close to the baseline. -/
theorem outer_integral_margin {m k : ℕ} (hk : 10 ≤ k) (hu : k ≤ 17) {tp : Spec} {b : Branch}
    (ht : tablesOK m k tp b = true) (has : anchorsOK m k tp b.anchors = true)
    (hint : integralOK m k tp b = true) (hden : b.start.den ∣ grid) :
    ∀ᶠ B : ℝ in 𝓝 (bandBaseline k), ∀ {alt : NQ → Spec} {a : ℝ} {mass : ℕ → ℝ},
      CoupledModel m k tp alt a mass → 0 < a → a ≤ real b.start →
        ∑ i ∈ Finset.range ⌊bandJoin k / a⌋₊, mass i ≤ B := by
  have hplain : layeredOK m (halfBound k) k (topHalf k tp) [tp] k b.tabs = true := ht
  unfold integralOK at hint
  rcases hi : b.integral with _ | i
  · simp only [hi] at hint
    filter_upwards [lt_mem_nhds (outer_stair_lt hk hu hden hint)] with B hB
    intro alt a mass hmodel ha hstart
    exact (outer_stair_bound hk ⟨hplain, rfl, Or.inl rfl⟩ hmodel ha hstart hint).trans hB.le
  · simp only [hi] at hint
    rcases han : b.anchors[i]? with _ | an
    · simp [han] at hint
    simp only [han, List.all_eq_true] at hint
    have hok := List.all_eq_true.mp has an (List.mem_of_getElem? han)
    let L := (anchorViews m tp b an).zip an.alts
    have hall : ∀ᶠ B : ℝ in 𝓝 (bandBaseline k), ∀ q ∈ L,
        real (outerStairTotal k q.1 b.start q.2.stair) < B := by
      apply (eventually_all_finite (List.finite_toSet L)).mpr
      exact fun q hq => lt_mem_nhds (outer_stair_lt hk hu hden (hint q hq))
    filter_upwards [hall] with B hB
    intro alt a mass hmodel ha hstart
    obtain ⟨q, hq, hreal⟩ := anchor_realized (by omega) hplain hmodel.alt_mem hok
    exact (outer_stair_bound hk hreal hmodel ha hstart (hint q hq)).trans (hB q hq).le

end Erdos361.Reciprocal
