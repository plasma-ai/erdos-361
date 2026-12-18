module

public import Erdos361.Certificates.Cert8A.Checker
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Real values of the affine expressions of Certificates 8.A and 8.B

At a least scale `a = (1 - μ) x₀ + μ x₁` between two knots, every affine function of the scale
takes the value `lerp μ` of its values at the knots. The same holds for the cuts and hole ends,
which the cell defines by this interpolation, so every comparison checked at both knots holds
at `a`. The row costs are affine plus positive parts, hence at most the interpolation of their
knot values. -/

@[expose] public section

namespace Erdos361.Certificates.Cert8A

/-- The convex combination `(1 - μ) y₀ + μ y₁` of the values at two knots. -/
def lerp (μ y₀ y₁ : ℝ) : ℝ := (1 - μ) * y₀ + μ * y₁

/-- Interpolation preserves inequalities. -/
theorem lerp_le {μ y₀ y₁ z₀ z₁ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (h₀ : y₀ ≤ z₀)
    (h₁ : y₁ ≤ z₁) : lerp μ y₀ y₁ ≤ lerp μ z₀ z₁ := by
  unfold lerp
  nlinarith

/-- Interpolation preserves strict inequalities. -/
theorem lerp_lt {μ y₀ y₁ z₀ z₁ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (h₀ : y₀ < z₀)
    (h₁ : y₁ < z₁) : lerp μ y₀ y₁ < lerp μ z₀ z₁ := by
  unfold lerp
  rcases hμ₀.eq_or_lt with rfl | hμ
  · linarith
  · nlinarith

/-- The interpolation of sums. -/
theorem lerp_add (μ y₀ y₁ z₀ z₁ : ℝ) :
    lerp μ (y₀ + z₀) (y₁ + z₁) = lerp μ y₀ y₁ + lerp μ z₀ z₁ := by
  unfold lerp
  ring

/-- The interpolation of differences. -/
theorem lerp_sub (μ y₀ y₁ z₀ z₁ : ℝ) :
    lerp μ (y₀ - z₀) (y₁ - z₁) = lerp μ y₀ y₁ - lerp μ z₀ z₁ := by
  unfold lerp
  ring

/-- The interpolation of a constant. -/
theorem lerp_const (μ c : ℝ) : lerp μ c c = c := by
  unfold lerp
  ring

/-- The interpolation of multiples. -/
theorem lerp_mul (μ c y₀ y₁ : ℝ) : lerp μ (c * y₀) (c * y₁) = c * lerp μ y₀ y₁ := by
  unfold lerp
  ring

/-- The positive part is convex. -/
theorem max_lerp_le {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (y₀ y₁ : ℝ) :
    max 0 (lerp μ y₀ y₁) ≤ lerp μ (max 0 y₀) (max 0 y₁) := by
  have h₀ := lerp_le hμ₀ hμ₁ (le_max_left 0 y₀) (le_max_left 0 y₁)
  have h₁ := lerp_le hμ₀ hμ₁ (le_max_right 0 y₀) (le_max_right 0 y₁)
  rw [lerp_const] at h₀
  exact max_le h₀ h₁

/-! ## Affine functions -/

/-- The value of an affine function at the real scale `a`. -/
def Aff.real (f : Aff) (a : ℝ) : ℝ := (f.c₀.val : ℝ) + (f.c₁.val : ℝ) * a

/-- Affine functions commute with interpolation. -/
theorem Aff.real_lerp (f : Aff) (μ x₀ x₁ : ℝ) :
    f.real (lerp μ x₀ x₁) = lerp μ (f.real x₀) (f.real x₁) := by
  unfold Aff.real lerp
  ring

/-- The checker's value at a rational scale is the real value there. -/
theorem Aff.eval_val (f : Aff) (x : NQ) : ((f.eval x).val : ℝ) = f.real (x.val : ℝ) := by
  simp only [Aff.eval, Aff.real, SQ.val_add, SQ.val_mul, SQ.val_ofNQ]
  push_cast
  ring

/-- The value of a constant. -/
@[simp] theorem Aff.real_const (c : SQ) (a : ℝ) : (Aff.const c).real a = c.val := by
  simp [Aff.const, Aff.real, SQ.val_ofNat]

/-- The value of a multiple of the scale. -/
@[simp] theorem Aff.real_scale (c : SQ) (a : ℝ) : (Aff.scale c).real a = c.val * a := by
  simp [Aff.scale, Aff.real, SQ.val_ofNat]

/-- The value of a sum. -/
@[simp] theorem Aff.real_add (f g : Aff) (a : ℝ) : (f.add g).real a = f.real a + g.real a := by
  simp only [Aff.add, Aff.real, SQ.val_add]
  push_cast
  ring

/-- The value of a difference. -/
@[simp] theorem Aff.real_sub (f g : Aff) (a : ℝ) : (f.sub g).real a = f.real a - g.real a := by
  simp only [Aff.sub, Aff.real, SQ.val_sub]
  push_cast
  ring

/-- The value of a multiple. -/
@[simp] theorem Aff.real_smul (c : SQ) (f : Aff) (a : ℝ) :
    (Aff.smul c f).real a = c.val * f.real a := by
  simp only [Aff.smul, Aff.real, SQ.val_mul]
  push_cast
  ring

/-- The value of an affine function given by its coefficients. -/
@[simp] theorem Aff.real_mk (c₀ c₁ : SQ) (a : ℝ) :
    (⟨c₀, c₁⟩ : Aff).real a = c₀.val + c₁.val * a := rfl

/-- The value of `n / d`. -/
@[simp] theorem val_frac (n : ℕ) {d : ℕ} (hd : 0 < d) : ((frac n d).val : ℝ) = n / d := by
  simp [frac, SQ.val_ofNQ, NQ.val_ofFrac n hd]

/-- The value of `2 K - 1`. -/
@[simp] theorem val_twoKm1 (K : ℕ) : ((twoKm1 K).val : ℝ) = 2 * K - 1 := by
  simp [twoKm1, SQ.val_sub, SQ.val_ofNat]

/-- The physical edge `i` at the real scale `a`. -/
theorem edgeAff_real (s : NQ) {M : ℕ} (hM : 0 < M) (k i : ℕ) (a : ℝ) :
    (edgeAff s M k i).real a = if i < k then (s.val : ℝ) - i * a / M else a := by
  unfold edgeAff
  cases h : Nat.blt i k
  · have : ¬ i < k := by rw [← Nat.blt_eq, h]; exact Bool.false_ne_true
    rw [ite_eq_right this, Bool.cond_false, Aff.real_scale, SQ.val_ofNat, Nat.cast_one,
      Rat.cast_one, one_mul]
  · have : i < k := by rw [← Nat.blt_eq]; exact h
    rw [ite_eq_left this, Bool.cond_true]
    simp only [Aff.real_mk, SQ.val_ofNQ, SQ.val_negate]
    push_cast
    rw [val_frac i hM]
    ring

/-! ## Functions of a member scale and the least scale -/

/-- The value of `c₀ + c₁ ζ + c₂ a`. -/
def Aff2.real (f : Aff2) (ζ a : ℝ) : ℝ :=
  (f.c₀.val : ℝ) + (f.c₁.val : ℝ) * ζ + (f.c₂.val : ℝ) * a

/-- The checker's value at rational arguments is the real value there. -/
theorem Aff2.eval_val (f : Aff2) (ζ : SQ) (x : NQ) :
    ((f.eval ζ x).val : ℝ) = f.real (ζ.val : ℝ) (x.val : ℝ) := by
  simp only [Aff2.eval, Aff2.real, SQ.val_add, SQ.val_mul, SQ.val_ofNQ]
  push_cast
  ring

/-- Along an affine member scale `ζ = g a`, the value is affine in the least scale. -/
theorem Aff2.real_comp_lerp (f : Aff2) (g : Aff) (μ x₀ x₁ : ℝ) :
    f.real (g.real (lerp μ x₀ x₁)) (lerp μ x₀ x₁) =
      lerp μ (f.real (g.real x₀) x₀) (f.real (g.real x₁) x₁) := by
  unfold Aff2.real Aff.real lerp
  ring

/-- The value is affine in the member scale. -/
theorem Aff2.real_lerp_left (f : Aff2) (ν ζ₀ ζ₁ a : ℝ) :
    f.real (lerp ν ζ₀ ζ₁) a = lerp ν (f.real ζ₀ a) (f.real ζ₁ a) := by
  unfold Aff2.real lerp
  ring

/-! ## Costs -/

/-- The real value of a cost: its affine part plus the positive parts of its terms. -/
def costReal (c : Aff × List Aff) (a : ℝ) : ℝ :=
  c.1.real a + (c.2.map fun f => max 0 (f.real a)).sum

/-- The checker's cost at a rational scale is the real cost there. -/
theorem costAt_val (c : Aff × List Aff) (x : NQ) :
    ((costAt c x).val : ℝ) = costReal c (x.val : ℝ) := by
  obtain ⟨f, fs⟩ := c
  induction fs with
  | nil => simp [costAt, costReal, Aff.eval_val]
  | cons g gs ih =>
    simp only [costAt, costReal, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [SQ.val_add, SQ.val_max0, Rat.cast_add, Rat.cast_max, Aff.eval_val, ih, Rat.cast_zero,
      max_comm]
    ring

/-- A cost at an interpolated scale is at most the interpolation of its knot values. -/
theorem costReal_lerp_le (c : Aff × List Aff) {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (x₀ x₁ : ℝ) : costReal c (lerp μ x₀ x₁) ≤ lerp μ (costReal c x₀) (costReal c x₁) := by
  obtain ⟨f, fs⟩ := c
  induction fs with
  | nil => simp [costReal, Aff.real_lerp]
  | cons g gs ih =>
    simp only [costReal, List.map_cons, List.sum_cons] at ih ⊢
    have h := max_lerp_le hμ₀ hμ₁ (g.real x₀) (g.real x₁)
    rw [← Aff.real_lerp] at h
    have := lerp_add μ (f.real x₀ + (gs.map fun f => max 0 (f.real x₀)).sum)
      (f.real x₁ + (gs.map fun f => max 0 (f.real x₁)).sum) (max 0 (g.real x₀))
      (max 0 (g.real x₁))
    unfold lerp at this ih h ⊢
    nlinarith

/-- The real weighted cost of the rows. -/
def rowsCostReal (s : NQ) (M k : ℕ) (a : ℝ) (rows : List (Row × NQ)) : ℝ :=
  (rows.map fun r => (r.2.val : ℝ) * costReal (r.1.cost s M k) a).sum

/-- The checker's row cost at a rational scale is the real one. -/
theorem rowsCost_val (s : NQ) (M k : ℕ) (x : NQ) (rows : List (Row × NQ)) :
    ((rowsCost s M k x rows).val : ℝ) = rowsCostReal s M k (x.val : ℝ) rows := by
  induction rows with
  | nil => simp [rowsCost, rowsCostReal, SQ.val_ofNat]
  | cons r rs ih =>
    simp only [rowsCost, rowsCostReal, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [SQ.val_add, SQ.val_mul, SQ.val_ofNQ, Rat.cast_add, Rat.cast_mul, costAt_val, ih]

/-- The row cost at an interpolated scale is at most the interpolation of its knot values. -/
theorem rowsCostReal_lerp_le (s : NQ) (M k : ℕ) (rows : List (Row × NQ)) {μ : ℝ}
    (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (x₀ x₁ : ℝ) :
    rowsCostReal s M k (lerp μ x₀ x₁) rows ≤
      lerp μ (rowsCostReal s M k x₀ rows) (rowsCostReal s M k x₁ rows) := by
  induction rows with
  | nil => simp [rowsCostReal, lerp]
  | cons r rs ih =>
    simp only [rowsCostReal, List.map_cons, List.sum_cons] at ih ⊢
    have hw : (0 : ℝ) ≤ r.2.val := by exact_mod_cast NQ.val_nonneg r.2
    have h := mul_le_mul_of_nonneg_left (costReal_lerp_le (r.1.cost s M k) hμ₀ hμ₁ x₀ x₁) hw
    unfold lerp at h ih ⊢
    nlinarith

end Erdos361.Certificates.Cert8A
