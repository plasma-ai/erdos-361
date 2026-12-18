module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos361

/-- Indices of uniform grid points on the circle with some lift in `[a,b]`. -/
noncomputable def gridWindow (q : ℕ) (a b : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range q).filter (fun j => ∃ k : ℤ, a ≤ (j : ℝ) / q + k ∧ (j : ℝ) / q + k ≤ b)

@[simp] theorem mem_gridWindow {j q : ℕ} {a b : ℝ} :
    j ∈ gridWindow q a b ↔ j < q ∧ ∃ k : ℤ, a ≤ (j : ℝ) / q + k ∧ (j : ℝ) / q + k ≤ b := by
  classical
  simp [gridWindow]

/-- A closed circular interval of length `b - a` contains at most `(b - a)q + 1`
grid points. Integer lifts include intervals crossing zero. -/
theorem card_gridWindow_le {q : ℕ} (hq : 0 < q) {a b : ℝ} (hab : a ≤ b) :
    ((gridWindow q a b).card : ℝ) ≤ (b - a) * q + 1 := by
  classical
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  let I := Finset.Icc ⌈a * q⌉ ⌊b * q⌋
  have hsub : gridWindow q a b ⊆ I.image (fun z : ℤ => (z % q).toNat) := by
    intro j hj
    obtain ⟨hjq, k, hlo, hhi⟩ := mem_gridWindow.mp hj
    refine Finset.mem_image.mpr ⟨(j : ℤ) + k * q, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · apply Int.ceil_le.mpr
      push_cast
      simpa [add_mul, hq'.ne'] using mul_le_mul_of_nonneg_right hlo hq'.le
    · apply Int.le_floor.mpr
      push_cast
      simpa [add_mul, hq'.ne'] using mul_le_mul_of_nonneg_right hhi hq'.le
    · rw [mul_comm k, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      rfl
  have hcard : (gridWindow q a b).card ≤ I.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hround : ⌈a * q⌉ ≤ ⌊b * q⌋ + 1 := by
    apply Int.ceil_le.mpr
    push_cast
    exact (mul_le_mul_of_nonneg_right hab hq'.le).trans (Int.lt_floor_add_one _).le
  have hI : (I.card : ℝ) = (⌊b * q⌋ : ℝ) + 1 - ⌈a * q⌉ := by
    exact_mod_cast Int.card_Icc_of_le _ _ hround
  have hbound : ((gridWindow q a b).card : ℝ) ≤ I.card := by exact_mod_cast hcard
  rw [hI] at hbound
  linarith [Int.le_ceil (a * q), Int.floor_le (b * q)]

/-- The fraction of the `q`-point orbit within radius `β` of a given endpoint
is at most `2β + 1/q`, uniformly in the location of that endpoint. -/
theorem gridWindow_strip_mass_le {q : ℕ} (hq : 0 < q) (t : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    (gridWindow q (t - β) (t + β)).card / (q : ℝ) ≤ 2 * β + 1 / q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  apply (div_le_iff₀ hq').mpr
  rw [add_mul, div_mul_cancel₀ _ hq'.ne']
  calc
    _ ≤ ((t + β) - (t - β)) * q + 1 := card_gridWindow_le hq (by linarith)
    _ = _ := by ring

/-- The union of strips about finitely many endpoints satisfies the same bound
multiplied by the number of endpoints. -/
theorem gridBoundary_mass_le {q : ℕ} (hq : 0 < q) (endpoints : Finset ℝ) {β : ℝ}
    (hβ : 0 ≤ β) :
    (endpoints.biUnion (fun t => gridWindow q (t - β) (t + β))).card / (q : ℝ) ≤
      endpoints.card * (2 * β + 1 / q) := by
  classical
  let window := fun t : ℝ => gridWindow q (t - β) (t + β)
  have hc : ((endpoints.biUnion window).card : ℝ) ≤ ∑ t ∈ endpoints, ((window t).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (Finset.card_biUnion_le (s := endpoints) (t := window))
  calc
    _ ≤ (∑ t ∈ endpoints, ((window t).card : ℝ)) / q :=
      div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)
    _ = ∑ t ∈ endpoints, ((window t).card : ℝ) / q := Finset.sum_div ..
    _ ≤ ∑ _t ∈ endpoints, (2 * β + 1 / q) :=
      Finset.sum_le_sum fun t _ => gridWindow_strip_mass_le hq t hβ
    _ = _ := by simp

/-- A common strip radius and order cutoff work for every sufficiently large
finite orbit. Both choices depend only on the endpoints and error tolerance. -/
theorem exists_gridBoundary_mass_le (endpoints : Finset ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ, 0 < β ∧ ∃ R : ℕ, ∀ q ≥ R, 0 < q ∧
      (endpoints.biUnion (fun t => gridWindow q (t - β) (t + β))).card / (q : ℝ) ≤ ε := by
  let d : ℝ := endpoints.card + 1
  have hd : 0 < d := by dsimp [d]; positivity
  let β := ε / (3 * d)
  have hβ : 0 < β := div_pos hε (by positivity)
  obtain ⟨R, hR⟩ := exists_nat_gt (1 / β)
  have hpos : (0 : ℝ) < R := (one_div_pos.mpr hβ).trans hR
  refine ⟨β, hβ, R, ?_⟩
  intro q hq
  have hqr : (R : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos := hpos.trans_le hqr
  have hsmall : 1 / (q : ℝ) ≤ β := (div_le_comm₀ hqpos hβ).mpr (hR.le.trans hqr)
  have hcount : (endpoints.card : ℝ) ≤ d := by dsimp [d]; linarith
  have hqnat : 0 < q := by exact_mod_cast hqpos
  refine ⟨hqnat, (gridBoundary_mass_le hqnat endpoints hβ.le).trans ?_⟩
  calc
    _ ≤ d * (2 * β + β) := mul_le_mul hcount (add_le_add_right hsmall _) (by positivity) hd.le
    _ = ε := by dsimp [β]; field_simp; ring

end Erdos361
