module

public import Erdos361.UpperBound.Outer.Envelope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A sharp rectangle error for the sparse envelope

The positive-part functions giving the envelope are affine off the mesh interval crossing
their respective knots. The trapezoid excess on a crossing interval is at most one eighth
of the squared mesh width. -/

@[expose] public section

namespace Erdos361

/-- The positive part at a specified knot. -/
private noncomputable def hinge (c y : ℝ) : ℝ := max (y - c) 0

/-- The positive part is continuous. -/
private theorem continuous_hinge (c : ℝ) : Continuous (hinge c) := by
  unfold hinge
  fun_prop

/-- The integral is the difference of squared positive parts divided by two. -/
private theorem integral_hinge (c : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, hinge c t = ((hinge c b) ^ 2 - (hinge c a) ^ 2) / 2 := by
  have hzero (a b : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
      ∫ t in a..b, hinge c t = 0 := by
    calc
      _ = ∫ _ in a..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hab] at ht
        exact max_eq_right (sub_nonpos.mpr (ht.2.trans hbc))
      _ = 0 := by simp
  have hline (a b : ℝ) (hca : c ≤ a) (hab : a ≤ b) :
      ∫ t in a..b, hinge c t = ((b - c) ^ 2 - (a - c) ^ 2) / 2 := by
    have heq : ∫ t in a..b, hinge c t = ∫ t in a..b, t - c := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      exact max_eq_left (sub_nonneg.mpr (hca.trans ht.1))
    have hid : IntervalIntegrable (fun t : ℝ => t) MeasureTheory.volume a b :=
      continuous_id.intervalIntegrable _ _
    rw [heq, intervalIntegral.integral_sub hid
      intervalIntegrable_const, integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  by_cases hbc : b ≤ c
  · rw [hzero a b hab hbc]
    unfold hinge
    rw [max_eq_right (sub_nonpos.mpr hbc), max_eq_right (sub_nonpos.mpr (hab.trans hbc))]
    ring
  by_cases hca : c ≤ a
  · rw [hline a b hca hab]
    unfold hinge
    rw [max_eq_left (sub_nonneg.mpr (hca.trans hab)), max_eq_left (sub_nonneg.mpr hca)]
  have hac : a ≤ c := le_of_not_ge hca
  have hcb : c ≤ b := le_of_not_ge hbc
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((continuous_hinge c).intervalIntegrable (μ := MeasureTheory.volume) a c)
    ((continuous_hinge c).intervalIntegrable (μ := MeasureTheory.volume) c b),
    hzero a c hac le_rfl, hline c b le_rfl hcb]
  unfold hinge
  rw [max_eq_left (sub_nonneg.mpr hcb), max_eq_right (sub_nonpos.mpr hac)]
  ring

/-- The excess of one trapezoid over its integral. -/
private noncomputable def trapHinge (c y w : ℝ) : ℝ :=
  w * (hinge c y + hinge c (y - w)) / 2 - ∫ t in (y - w)..y, hinge c t

/-- The excess is nonnegative and vanishes off the interval containing the knot. -/
private theorem trapHinge_bounds (c y : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ trapHinge c y w ∧
      trapHinge c y w ≤ if y - w < c ∧ c < y then w ^ 2 / 8 else 0 := by
  unfold trapHinge
  rw [integral_hinge c (by linarith)]
  unfold hinge
  rcases le_or_gt y c with h | h
  · rw [max_eq_right (by linarith : y - c ≤ 0), max_eq_right (by linarith : y - w - c ≤ 0),
      ite_eq_right (fun h' => not_lt_of_ge h h'.2)]
    constructor <;> ring_nf <;> exact le_rfl
  rcases le_or_gt c (y - w) with h' | h'
  · rw [max_eq_left (by linarith : 0 ≤ y - c), max_eq_left (by linarith : 0 ≤ y - w - c),
      ite_eq_right (fun t => not_lt_of_ge h' t.1)]
    constructor <;> ring_nf <;> exact le_rfl
  rw [max_eq_left (by linarith : 0 ≤ y - c), max_eq_right (by linarith : y - w - c ≤ 0),
    ite_eq_left ⟨h', h⟩]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ w - (y - c) by linarith)]
  · nlinarith [sq_nonneg (2 * (y - c) - w)]

/-- At most one trapezoid can contain the knot in its interior. -/
private theorem sum_trapHinge_bounds (c y : ℝ) {w : ℝ} (hw : 0 ≤ w) (M : ℕ) :
    0 ≤ ∑ i ∈ Finset.range M, trapHinge c (y - i * w) w ∧
      (∑ i ∈ Finset.range M, trapHinge c (y - i * w) w) ≤
        if y - M * w < c ∧ c < y then w ^ 2 / 8 else 0 := by
  induction M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, le_refl, true_and, Nat.cast_zero, zero_mul,
      sub_zero]
    split
    · positivity
    · exact le_rfl
  | succ M ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    obtain ⟨h0, h1⟩ := trapHinge_bounds c (y - M * w) hw
    constructor
    · linarith [ih.1]
    by_cases hold : y - (M : ℝ) * w < c ∧ c < y
    · rw [ite_eq_left hold] at ih
      rw [ite_eq_right (fun h => lt_asymm hold.1 h.2)] at h1
      rw [ite_eq_left ⟨by nlinarith [hold.1], hold.2⟩]
      linarith [ih.2]
    rw [ite_eq_right hold] at ih
    by_cases hnew : y - (M : ℝ) * w - w < c ∧ c < y - M * w
    · rw [ite_eq_left hnew] at h1
      rw [ite_eq_left ⟨by nlinarith [hnew.1], by nlinarith [hnew.2, Nat.cast_nonneg (α := ℝ) M]⟩]
      linarith [ih.2]
    rw [ite_eq_right hnew] at h1
    split <;> nlinarith [ih.2, sq_nonneg w]

/-- The coefficients of the positive parts are the slope changes of the envelope. -/
private theorem sparseEnvelope_eq_hinges (y : ℝ) :
    sparseEnvelope y = 1 + 2 * hinge (1 / 2) y - 2 * hinge 1 y + 3 / 2 * hinge (4 / 3) y := by
  unfold sparseEnvelope hinge
  by_cases h₁ : y ≤ 1 / 2
  · rw [min_eq_left (by linarith : 2 * y ≤ 2), max_eq_left (by linarith : 2 * y ≤ 1),
      max_eq_left (by linarith : 3 * y / 2 ≤ 1), max_eq_right (by linarith : y - 1 / 2 ≤ 0),
      max_eq_right (by linarith : y - 1 ≤ 0), max_eq_right (by linarith : y - 4 / 3 ≤ 0)]
    ring
  rw [max_eq_left (by linarith : 0 ≤ y - 1 / 2)]
  by_cases h₂ : y ≤ 1
  · rw [min_eq_left (by linarith : 2 * y ≤ 2), max_eq_right (by linarith : 1 ≤ 2 * y),
      max_eq_left (by linarith : 3 * y / 2 ≤ 2 * y),
      max_eq_right (by linarith : y - 1 ≤ 0), max_eq_right (by linarith : y - 4 / 3 ≤ 0)]
    ring
  rw [min_eq_right (by linarith : 2 ≤ 2 * y), max_eq_right (by norm_num : (1 : ℝ) ≤ 2),
    max_eq_left (by linarith : 0 ≤ y - 1)]
  rcases le_total y (4 / 3) with h₃ | h₃
  · rw [max_eq_left (by linarith : 3 * y / 2 ≤ 2), max_eq_right (sub_nonpos.mpr h₃)]
    ring
  · rw [max_eq_right (by linarith : 2 ≤ 3 * y / 2), max_eq_left (sub_nonneg.mpr h₃)]
    ring

/-- The rectangle error equals half the endpoint change times the width, plus the
signed sum of the three trapezoid errors. -/
private theorem rectangle_sparseEnvelope_eq (y w : ℝ) :
    w * sparseEnvelope y =
      (∫ t in (y - w)..y, sparseEnvelope t) +
        w * (sparseEnvelope y - sparseEnvelope (y - w)) / 2 +
        (2 * trapHinge (1 / 2) y w - 2 * trapHinge 1 y w + 3 / 2 * trapHinge (4 / 3) y w) := by
  have hint (c r : ℝ) : IntervalIntegrable (fun t => r * hinge c t)
      MeasureTheory.volume (y - w) y :=
    (continuous_const.mul (continuous_hinge c)).intervalIntegrable _ _
  conv in (∫ t in (y - w)..y, sparseEnvelope t) =>
    rw [show sparseEnvelope = fun t => 1 + 2 * hinge (1 / 2) t - 2 * hinge 1 t +
      3 / 2 * hinge (4 / 3) t from funext sparseEnvelope_eq_hinges]
  have hfirst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ))
      MeasureTheory.volume (y - w) y := intervalIntegrable_const
  rw [intervalIntegral.integral_add ((hfirst.add (hint _ _)).sub (hint _ _)) (hint _ _),
    intervalIntegral.integral_sub (hfirst.add (hint _ _)) (hint _ _),
    intervalIntegral.integral_add hfirst (hint _ _), intervalIntegral.integral_const, smul_eq_mul]
  simp only [intervalIntegral.integral_const_mul, sparseEnvelope_eq_hinges, trapHinge]
  ring

/-- The integral and endpoint terms telescope along the mesh. -/
private theorem sum_rectangle_sparseEnvelope_eq (y w : ℝ) (M : ℕ) :
    (∑ i ∈ Finset.range M, w * sparseEnvelope (y - i * w)) =
      (∫ t in (y - M * w)..y, sparseEnvelope t) +
      w * (sparseEnvelope y - sparseEnvelope (y - M * w)) / 2 +
      (2 * (∑ i ∈ Finset.range M, trapHinge (1 / 2) (y - i * w) w) -
        2 * (∑ i ∈ Finset.range M, trapHinge 1 (y - i * w) w) +
        3 / 2 * (∑ i ∈ Finset.range M, trapHinge (4 / 3) (y - i * w) w)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hstep := rectangle_sparseEnvelope_eq (y - M * w) w
    have heq : y - M * w - w = y - (M + 1 : ℕ) * w := by push_cast; ring
    rw [heq] at hstep
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (continuous_sparseEnvelope.intervalIntegrable (μ := MeasureTheory.volume)
        (y - (M + 1 : ℕ) * w) (y - M * w))
      (continuous_sparseEnvelope.intervalIntegrable (μ := MeasureTheory.volume) (y - M * w) y)
    simp only [Finset.sum_range_succ, ih]
    linarith

/-- The right-endpoint sum of the sparse envelope has rectangle error at most
the mesh width times half the scaled cutoff plus seven sixteenths of its square. -/
theorem sum_sparseEnvelope_le_sharp {y w top : ℝ} (hw : 0 ≤ w) {M : ℕ}
    (hM : M * w ≤ y) (hy : y ≤ top) (htop : 4 / 3 ≤ top) (htop' : top ≤ 2) :
    ∑ i ∈ Finset.range M, w * sparseEnvelope (y - i * w) ≤
      3 * top ^ 2 / 4 + 7 / 12 + w * top / 2 + 7 * w ^ 2 / 16 := by
  have hmono : ∫ t in (y - M * w)..y, sparseEnvelope t ≤ ∫ t in (0 : ℝ)..top, sparseEnvelope t :=
    intervalIntegral.integral_mono_interval (by linarith)
      (sub_le_self y (mul_nonneg (Nat.cast_nonneg M) hw)) hy
      (MeasureTheory.ae_of_all _ fun t => zero_le_one.trans (one_le_sparseEnvelope t))
      (continuous_sparseEnvelope.intervalIntegrable _ _)
  rw [integral_sparseEnvelope htop] at hmono
  have hval : sparseEnvelope top = 3 * top / 2 := by
    rw [sparseEnvelope, min_eq_right (by linarith : 2 ≤ 2 * top),
      max_eq_right (by norm_num : (1 : ℝ) ≤ 2), max_eq_right (by linarith)]
  have hdiff : sparseEnvelope y - sparseEnvelope (y - M * w) ≤ top := by
    have h₁ := sparseEnvelope_mono hy
    rw [hval] at h₁
    linarith [one_le_sparseEnvelope (y - ↑M * w)]
  have hknot (c : ℝ) :
      (∑ i ∈ Finset.range M, trapHinge c (y - i * w) w) ≤ w ^ 2 / 8 :=
    (sum_trapHinge_bounds c y hw M).2.trans (by split; exacts [le_rfl, by positivity])
  rw [sum_rectangle_sparseEnvelope_eq]
  nlinarith [mul_le_mul_of_nonneg_left hdiff hw, hknot (1 / 2), hknot (4 / 3),
    (sum_trapHinge_bounds 1 y hw M).1]

end Erdos361
