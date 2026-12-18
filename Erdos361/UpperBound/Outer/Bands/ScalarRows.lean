module

public import Erdos361.UpperBound.Outer.Band
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The scalar row estimate at the join of a reciprocal band -/

@[expose] public section

namespace Erdos361

/-- The common base at the join of the two affine pieces of a reciprocal band. -/
noncomputable def bandBaseline (k : ℕ) : ℝ := 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))

/-- The join of the constant and slope-one pieces of `bandBase`. -/
noncomputable def bandJoin (k : ℕ) : ℝ := ((k : ℝ) + 3) * bandBaseline k

/-- The join is in the reciprocal band. -/
theorem bandJoin_mem {k : ℕ} (hk : 1 ≤ k) :
    1 / ((k : ℝ) + 1) ≤ bandJoin k ∧ bandJoin k ≤ 1 / (k : ℝ) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [bandJoin, bandBaseline, mul_one_div]
  constructor <;> rw [div_le_div_iff₀ (by positivity) (by positivity)] <;> nlinarith

/-- The base is the maximum of the join baseline and a ramp from that baseline. -/
theorem bandBase_eq_bandBaseline_add (k : ℕ) (s : ℝ) :
    bandBase k s = bandBaseline k + max 0 (s - bandJoin k) := by
  have hjoin : bandJoin k = bandBaseline k + 1 / ((k : ℝ) + 1) := by
    unfold bandJoin bandBaseline
    field_simp
    ring
  rw [add_max, add_zero, bandBase, hjoin]
  change max (bandBaseline k) (s - 1 / ((k : ℝ) + 1)) = _
  congr 1
  ring

/-- The largest arity whose word at height `t` has cost strictly below `1 + a`. -/
noncomputable def scalarArity (a t : ℝ) : ℕ := ⌈(1 + a) / t⌉₊ - 1

/-- Increasing the minimum and decreasing the height can only increase the scalar arity. -/
theorem scalarArity_mono {l a t u : ℝ} (hl : 0 ≤ l) (ha : l ≤ a) (ht : 0 < t)
    (htu : t ≤ u) : scalarArity l u ≤ scalarArity a t := by
  unfold scalarArity
  apply Nat.sub_le_sub_right
  apply Nat.ceil_mono
  exact (div_le_div_of_nonneg_left (by linarith) ht htu).trans
    (div_le_div_of_nonneg_right (by linarith) ht.le)

/-- The reciprocal arity is allowed at sampled heights, including exact reciprocals. -/
theorem floor_recip_le_scalarArity {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ⌊1 / t⌋₊ ≤ scalarArity a t := by
  unfold scalarArity
  have hlt : (⌊1 / t⌋₊ : ℝ) < (1 + a) / t :=
    (Nat.floor_le (by positivity)).trans_lt (div_lt_div_of_pos_right (by linarith) ht)
  have h := Nat.lt_ceil.mpr hlt
  omega

/-- The nonterminal scalar density, with separate small and large quotient bounds. -/
noncomputable def scalarDensity (P L : ℕ → ℝ) (cap : ℝ) (h : ℕ) : ℝ :=
  min (max (P h / 2) (L h)) cap

/-- The terminal mass bound. The small-index, large-index and diverging-index alternatives
use the same physical strip, and the top projection supplies a second bound on its mass. -/
noncomputable def scalarLast (P L : ℕ → ℝ) (cap strip a w : ℝ) (h : ℕ) : ℝ :=
  min (min w (max (min (a * P h / 2) (w * P h)) (max (w * L h) (a / h))))
    (min (w * strip) (a * cap))

/-- The scalar row inequalities on the numerical samples at the join. Empty samples have
zero mass. The terminal sample is counted in a physical strip of width `s_* - M a`. -/
def ScalarRowModel (k : ℕ) (a : ℝ) (P L : ℕ → ℝ) (cap strip : ℝ) (mass : ℕ → ℝ) : Prop :=
  let s₀ := bandJoin k
  let M := ⌊s₀ / a⌋₊
  let w := s₀ - M * a
  let h := fun i : ℕ => scalarArity a (s₀ - i * a)
  (∀ i < M - 1, mass i ≤ a * scalarDensity P L cap (h i)) ∧
    (0 < M → mass (M - 1) ≤ scalarLast P L cap strip a w (h (M - 1)))

/-- Every row in the model is bounded by the nonterminal estimate for that row if `1 / h`
is already included in the large-index estimate and the last strip is no wider than `a`. -/
theorem scalarRowModel_le_density {k : ℕ} {a cap strip : ℝ} {P L : ℕ → ℝ} {mass : ℕ → ℝ}
    (ha : 0 < a) (hL : ∀ h, 0 ≤ L h ∧ 1 / (h : ℝ) ≤ L h)
    (hm : ScalarRowModel k a P L cap strip mass) {i : ℕ} (hi : i < ⌊bandJoin k / a⌋₊) :
    mass i ≤ a * scalarDensity P L cap (scalarArity a (bandJoin k - i * a)) := by
  let M := ⌊bandJoin k / a⌋₊
  let w := bandJoin k - M * a
  let h := scalarArity a (bandJoin k - i * a)
  change i < M at hi
  rcases lt_or_ge i (M - 1) with hbefore | hlast
  · exact hm.1 i hbefore
  · have hieq : i = M - 1 := by omega
    have hrel : mass i ≤ scalarLast P L cap strip a w h := by
      dsimp only [h]
      rw [hieq]
      exact hm.2 (by omega)
    have hw : w ≤ a := by
      have hfloor := Nat.lt_floor_add_one (bandJoin k / a)
      have h := (div_lt_iff₀ ha).mp hfloor
      unfold w
      change bandJoin k < ((M : ℝ) + 1) * a at h
      linarith
    have hLw : w * L h ≤ a * L h := mul_le_mul_of_nonneg_right hw (hL h).1
    have harity : a / (h : ℝ) ≤ a * L h := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (hL h).2 ha.le
    refine hrel.trans ?_
    unfold scalarLast scalarDensity
    rw [mul_min_of_nonneg _ _ ha.le, mul_max_of_nonneg _ _ ha.le]
    refine le_min ?_ ((min_le_right _ _).trans (min_le_right _ _))
    refine (min_le_left _ _).trans ((min_le_right _ _).trans (max_le ?_ ?_))
    · rw [← mul_div_assoc]
      exact (min_le_left _ _).trans (le_max_left _ _)
    · exact (max_le hLw harity).trans (le_max_right _ _)

end Erdos361
