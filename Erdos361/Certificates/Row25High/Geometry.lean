module

public import Erdos361.Certificates.Row25High.Checker
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Affine bounds on the clipped High cells

The upper edge changes from `zHi * s` to one tenth at their intersection.
The lower edge remains `zLo * s`. Each of the two pieces is a trapezoid.
-/

@[expose] public section

namespace Erdos361.Certificates.Row25High

/-- An affine form of the cutoff and scale. -/
structure Affine where
  cutoff : ℚ
  scale : ℚ
  constant : ℚ

/-- The value of an affine form at a rational point. -/
def Affine.at (f : Affine) (s a : ℚ) : ℚ :=
  f.cutoff * s + f.scale * a + f.constant

/-- The value of an affine form at the actual cutoff and scale. -/
noncomputable def Affine.val (f : Affine) (s a : ℝ) : ℝ :=
  (f.cutoff : ℝ) * s + (f.scale : ℝ) * a + (f.constant : ℝ)

private theorem Affine.cast_at (f : Affine) (s a : ℚ) :
    (f.at s a : ℝ) = f.val s a := by
  simp [Affine.at, Affine.val]

/-- A trapezoid with lower edge `left * s` and upper edge `right * s + offset`. -/
structure Slice where
  lo : ℚ
  hi : ℚ
  left : ℚ
  right : ℚ
  offset : ℚ

/-- The four corner inequalities, skipping a slice with an empty cutoff interval. -/
def Slice.affineOK (p : Slice) (f : Affine) : Bool :=
  decide (p.hi < p.lo ∨
    f.at p.lo (p.left * p.lo) ≤ 0 ∧ f.at p.lo (p.right * p.lo + p.offset) ≤ 0 ∧
    f.at p.hi (p.left * p.hi) ≤ 0 ∧ f.at p.hi (p.right * p.hi + p.offset) ≤ 0)

private theorem affine_line_le {l r s A B C : ℝ} (hls : l ≤ s) (hsr : s ≤ r)
    (h₀ : A * l + B ≤ C) (h₁ : A * r + B ≤ C) : A * s + B ≤ C := by
  rcases le_or_gt 0 A with hA | hA
  · exact (add_le_add (mul_le_mul_of_nonneg_left hsr hA) le_rfl).trans h₁
  · exact (add_le_add (mul_le_mul_of_nonpos_left hls hA.le) le_rfl).trans h₀

/-- A checked affine inequality holds throughout a slice. -/
theorem Slice.affine_le {p : Slice} {f : Affine} (h : p.affineOK f = true)
    {s a : ℝ} (hls : (p.lo : ℝ) ≤ s) (hsr : s ≤ (p.hi : ℝ))
    (hla : (p.left : ℝ) * s ≤ a) (har : a ≤ (p.right : ℝ) * s + (p.offset : ℝ)) :
    f.val s a ≤ 0 := by
  simp only [Slice.affineOK, decide_eq_true_eq] at h
  rcases h with hempty | ⟨hl₀, hr₀, hl₁, hr₁⟩
  · have hemptyR : (p.hi : ℝ) < p.lo := by exact_mod_cast hempty
    linarith
  have hcast {x y : ℚ} (hx : f.at x y ≤ 0) : f.val (x : ℝ) (y : ℝ) ≤ 0 := by
    rw [← f.cast_at]
    exact_mod_cast hx
  have hline {z b : ℝ}
      (h₀ : f.val (p.lo : ℝ) (z * (p.lo : ℝ) + b) ≤ 0)
      (h₁ : f.val (p.hi : ℝ) (z * (p.hi : ℝ) + b) ≤ 0) :
      f.val s (z * s + b) ≤ 0 := by
    simp only [Affine.val] at h₀ h₁ ⊢
    have h₀' : ((f.cutoff : ℝ) + (f.scale : ℝ) * z) * (p.lo : ℝ) +
        ((f.scale : ℝ) * b + (f.constant : ℝ)) ≤ 0 := by linarith only [h₀]
    have h₁' : ((f.cutoff : ℝ) + (f.scale : ℝ) * z) * (p.hi : ℝ) +
        ((f.scale : ℝ) * b + (f.constant : ℝ)) ≤ 0 := by linarith only [h₁]
    linarith only [affine_line_le hls hsr h₀' h₁']
  rcases le_or_gt 0 (f.scale : ℝ) with hf | hf
  · have hu := hline (z := (p.right : ℝ)) (b := (p.offset : ℝ))
      (by simpa using hcast hr₀) (by simpa using hcast hr₁)
    simp only [Affine.val] at hu ⊢
    linarith only [hu, mul_le_mul_of_nonneg_left har hf]
  · have hl := hline (z := (p.left : ℝ)) (b := 0)
      (by simpa using hcast hl₀) (by simpa using hcast hl₁)
    simp only [Affine.val, add_zero] at hl ⊢
    linarith only [hl, mul_le_mul_of_nonpos_left hla hf.le]

/-- The part whose upper edge is the upper ratio. -/
def Cell.belowClip (c : Cell) : Slice :=
  ⟨c.sLo, min c.sHi ((1 / 10) / c.zHi), c.zLo, c.zHi, 0⟩

/-- The part whose upper edge is the scale cap. -/
def Cell.atClip (c : Cell) : Slice :=
  ⟨max c.sLo ((1 / 10) / c.zHi), min c.sHi ((1 / 10) / c.zLo),
    c.zLo, 0, 1 / 10⟩

/-- Test the affine inequality on both pieces. -/
def Cell.affineOK (c : Cell) (f : Affine) : Bool :=
  c.belowClip.affineOK f && c.atClip.affineOK f

/-- Membership in the closed High cell. -/
def Cell.Contains (c : Cell) (s a : ℝ) : Prop :=
  (c.sLo : ℝ) ≤ s ∧ s ≤ (c.sHi : ℝ) ∧
    (c.zLo : ℝ) * s ≤ a ∧ a ≤ (c.zHi : ℝ) * s ∧ a ≤ 1 / 10

/-- The affine corner test holds at every point of the clipped cell. -/
theorem Cell.affine_le {c : Cell} {f : Affine} (h : c.affineOK f = true)
    {s a : ℝ} (hc : c.Contains s a) (hzLo : (0 : ℝ) < c.zLo) (_hzHi : (0 : ℝ) < c.zHi) :
    f.val s a ≤ 0 := by
  obtain ⟨hsLo, hsHi, hzL, hzH, ha⟩ := hc
  simp only [Cell.affineOK, Bool.and_eq_true] at h
  rcases le_total s ((1 / 10) / (c.zHi : ℝ)) with hs | hs
  · exact Slice.affine_le h.1 hsLo (by simpa [Cell.belowClip] using le_min hsHi hs) hzL
      (by simpa [Cell.belowClip] using hzH)
  · have hclip : s ≤ (1 / 10) / (c.zLo : ℝ) :=
      (le_div_iff₀ hzLo).mpr (by linarith)
    exact Slice.affine_le h.2 (by simpa [Cell.atClip] using max_le hsLo hs)
      (by simpa [Cell.atClip] using le_min hsHi hclip) hzL (by simpa [Cell.atClip] using ha)

/-- The largest corner value, with zero included for empty pieces. -/
def Slice.maxAt (p : Slice) (f : Affine) : ℚ :=
  if p.hi < p.lo then 0 else
    max 0 (max (max (f.at p.lo (p.left * p.lo)) (f.at p.lo (p.right * p.lo + p.offset)))
      (max (f.at p.hi (p.left * p.hi)) (f.at p.hi (p.right * p.hi + p.offset))))

/-- The maximum of the corner values in both pieces. -/
def Cell.maxAt (c : Cell) (f : Affine) : ℚ :=
  max (c.belowClip.maxAt f) (c.atClip.maxAt f)

/-- The affine corner bound includes zero. -/
theorem Cell.maxAt_nonneg (c : Cell) (f : Affine) : 0 ≤ c.maxAt f := by
  apply le_trans _ (le_max_left _ _)
  unfold Slice.maxAt
  split
  · exact le_rfl
  · exact le_max_left _ _

private theorem Slice.affineOK_of_maxAt_le (p : Slice) (f : Affine) (C : ℚ)
    (hC : p.maxAt f ≤ C) :
    p.affineOK { f with constant := f.constant - C } = true := by
  simp only [Slice.affineOK, decide_eq_true_eq]
  by_cases h : p.hi < p.lo
  · exact Or.inl h
  · simp only [Slice.maxAt, ite_eq_right h, max_le_iff] at hC
    rcases hC with ⟨-, ⟨h₁, h₂⟩, h₃, h₄⟩
    right
    unfold Affine.at at *
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The maximum of the affine corner values is an upper bound on the cell. -/
theorem Cell.le_maxAt {c : Cell} {f : Affine} {s a : ℝ} (hc : c.Contains s a)
    (hzLo : (0 : ℝ) < c.zLo) (hzHi : (0 : ℝ) < c.zHi) :
    f.val s a ≤ (c.maxAt f : ℝ) := by
  have h : c.affineOK { f with constant := f.constant - c.maxAt f } = true := by
    simp only [Cell.affineOK, Bool.and_eq_true]
    exact ⟨c.belowClip.affineOK_of_maxAt_le f _ (le_max_left _ _),
      c.atClip.affineOK_of_maxAt_le f _ (le_max_right _ _)⟩
  have hle := Cell.affine_le h hc hzLo hzHi
  simp only [Affine.val, Rat.cast_sub] at hle ⊢
  linarith

/-- The least slack of the four corner inequalities. -/
def Slice.slack (p : Slice) (f : Affine) : ℚ :=
  if p.hi < p.lo then 1 else
    min (min (-f.at p.lo (p.left * p.lo)) (-f.at p.lo (p.right * p.lo + p.offset)))
      (min (-f.at p.hi (p.left * p.hi)) (-f.at p.hi (p.right * p.hi + p.offset)))

/-- A positive common slack checks a strict affine inequality. -/
def Cell.strictAffineOK (c : Cell) (f : Affine) : Bool :=
  decide (0 < min (c.belowClip.slack f) (c.atClip.slack f))

private theorem Slice.affineOK_of_slack (p : Slice) (f : Affine) (δ : ℚ)
    (hδ : δ ≤ p.slack f) : p.affineOK { f with constant := f.constant + δ } = true := by
  simp only [Slice.affineOK, decide_eq_true_eq]
  by_cases h : p.hi < p.lo
  · exact Or.inl h
  · simp only [Slice.slack, ite_eq_right h, le_min_iff] at hδ
    rcases hδ with ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    right
    unfold Affine.at at *
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The strict affine check gives strict inequality at every cell point. -/
theorem Cell.affine_lt {c : Cell} {f : Affine} (h : c.strictAffineOK f = true)
    {s a : ℝ} (hc : c.Contains s a) (hzLo : (0 : ℝ) < c.zLo) (hzHi : (0 : ℝ) < c.zHi) :
    f.val s a < 0 := by
  let δ := min (c.belowClip.slack f) (c.atClip.slack f)
  have hδ : (0 : ℝ) < δ := by
    simp only [Cell.strictAffineOK, decide_eq_true_eq] at h
    exact_mod_cast h
  have hcheck : c.affineOK { f with constant := f.constant + δ } = true := by
    simp only [Cell.affineOK, Bool.and_eq_true]
    exact ⟨c.belowClip.affineOK_of_slack f δ (min_le_left _ _),
      c.atClip.affineOK_of_slack f δ (min_le_right _ _)⟩
  have hle := Cell.affine_le hcheck hc hzLo hzHi
  simp only [Affine.val, Rat.cast_add] at hle ⊢
  linarith

end Erdos361.Certificates.Row25High
