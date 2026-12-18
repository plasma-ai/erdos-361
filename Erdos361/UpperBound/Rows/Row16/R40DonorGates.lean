module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The translated Lev comparisons for the R40 donor cells -/

@[expose] public section

namespace Erdos361.Row16

/-- The certified upper bound for the left end of a translated donor interval.
In the retained case the leftmost donor member is the least period. -/
def r40Left (retain : Bool) (v b z : ℝ) (d k h : ℕ) : ℝ :=
  if retain then
    ((h : ℝ) - 2 * k) * v + 2 * k * b - k * (k + 1) * d * z
  else
    (h : ℝ) * b - k * (h - (k : ℝ) + 1) * d * z

/-- The certified lower bound for the right end of a translated donor interval. -/
def r40Right (v z : ℝ) (d k h : ℕ) : ℝ :=
  (h : ℝ) * v + k * (h - (k : ℝ) + 1) * d * z

/-- The width bound using lower span when the arity is at least four times the parameter. -/
def r40WidthLong (z : ℝ) (d k h : ℕ) : ℝ :=
  (k : ℝ) * (h - 2 * (k : ℝ) + 2) * d * z

/-- The short-arity width bound using the upper span supplied by the Lev parameter. -/
def r40WidthParameter (z : ℝ) (d k h : ℕ) : ℝ :=
  ((h : ℝ) - 2 * k) * (k + 1) * d * z

/-- The short-arity width bound using the upper span of the physical donor region. -/
def r40WidthSpan (v b z : ℝ) (d k h : ℕ) : ℝ :=
  ((h : ℝ) - 4 * k) * (b - v) + 2 * k * (k + 1) * d * z

/-- The packing, direct-hit and width alternatives for a fixed difference step and Lev
parameter in the R40 cell. The witness uses the same arity for the left and right gates. -/
def R40DonorGate (retain : Bool) (a v b z : ℝ) (d k : ℕ) : Prop :=
  b - v < (d : ℝ) * k * z ∨
    ∃ h : ℕ, 2 * k ≤ h ∧ d ∣ h ∧ r40Left retain v b z d k h < 1 ∧
      (1 < r40Right v z d k h ∨
        (4 * k ≤ h ∧ (d : ℝ) * a < r40WidthLong z d k h) ∨
        (h < 4 * k ∧
          ((d : ℝ) * a < r40WidthParameter z d k h ∨ (d : ℝ) * a < r40WidthSpan v b z d k h)))

/-- The positive donor budget and the ten possible translated Lev types of an R40 cell. -/
def R40DonorGates (retain : Bool) (a v b z : ℝ) : Prop :=
  0 < z ∧ b - v < 6 * z ∧
    ∀ d k : ℕ, 0 < d → 0 < k → d * k ≤ 5 → R40DonorGate retain a v b z d k

/-- The actual left end of the limiting translated Lev interval. -/
def r40LevLeft (f w m : ℝ) (d k h : ℕ) : ℝ :=
  (h : ℝ) * f + 2 * k * w - k * (k + 1) * d * m

/-- The actual right end of the limiting translated Lev interval. -/
def r40LevRight (f w m : ℝ) (d k h : ℕ) : ℝ :=
  (h : ℝ) * f + (h - 2 * (k : ℝ)) * w + k * (k + 1) * d * m

/-- A donor above the certified mass has an admissible arity whose actual translated
interval either straddles the target or starts below it and can be padded. -/
theorem r40_donor_interval {retain : Bool} {a v b z f w m : ℝ} {d k : ℕ}
    (gates : R40DonorGates retain a v b z) (hm : z ≤ m) (hf : v ≤ f) (hb : f + w ≤ b)
    (hkeep : retain = true → f = v) (hd : 0 < d) (hk : 0 < k)
    (hlower : (d : ℝ) * k * m ≤ w) (hupper : w ≤ (d : ℝ) * (k + 1) * m) :
    ∃ h : ℕ, 2 * k ≤ h ∧ d ∣ h ∧ r40LevLeft f w m d k h < 1 ∧
      (1 < r40LevRight f w m d k h ∨
        (d : ℝ) * a < r40LevRight f w m d k h - r40LevLeft f w m d k h) := by
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hspan : w ≤ b - v := by linarith only [hf, hb]
  have hdk : d * k ≤ 5 := by
    by_contra! h
    have h₆ : (6 : ℝ) ≤ (d : ℝ) * k := by exact_mod_cast (show 6 ≤ d * k by omega)
    have hmul := mul_le_mul_of_nonneg_right h₆ gates.1.le
    have hm' := mul_le_mul_of_nonneg_left hm (mul_nonneg hdR hkR)
    linarith only [hmul, hm', hlower, hspan, gates.2.1]
  rcases gates.2.2 d k hd hk hdk with hpack | ⟨h, hh, hdiv, hleft, hcase⟩
  · have hm' := mul_le_mul_of_nonneg_left hm (mul_nonneg hdR hkR)
    linarith only [hpack, hm', hlower, hspan]
  have hh' : (2 : ℝ) * k ≤ h := by exact_mod_cast hh
  have hhR : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have hₖ : 0 ≤ (h : ℝ) - k + 1 := by linarith only [hh', hkR]
  have hml := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (k : ℝ) * (k + 1) * d by positivity)
  have hmr := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (k : ℝ) * (h - (k : ℝ) + 1) * d by positivity)
  have hl : r40LevLeft f w m d k h ≤ r40Left retain v b z d k h := by
    cases hret : retain
    · have hs := mul_le_mul_of_nonneg_left hlower (sub_nonneg.mpr hh')
      have hp := mul_le_mul_of_nonneg_left hb hhR
      simp only [r40LevLeft, r40Left, Bool.false_eq_true, ite_false]
      linarith only [hs, hp, hmr]
    · have heq := hkeep hret
      have hp := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * (k : ℝ) by positivity)
      simp only [r40LevLeft, r40Left, ite_true]
      rw [heq] at hp ⊢
      linarith only [hp, hml]
  refine ⟨h, hh, hdiv, hl.trans_lt hleft, ?_⟩
  rcases hcase with hr | ⟨hwide, hw⟩ | ⟨hshort, hw | hw⟩
  · left
    apply hr.trans_le
    have hf' := mul_le_mul_of_nonneg_left hf hhR
    have hs := mul_le_mul_of_nonneg_left hlower (sub_nonneg.mpr hh')
    unfold r40LevRight r40Right
    linarith only [hf', hs, hmr]
  · right
    apply hw.trans_le
    have hwideR : (4 : ℝ) * k ≤ h := by exact_mod_cast hwide
    have hcoef : 0 ≤ (h : ℝ) - 2 * k + 2 := by linarith only [hh']
    have hmass := mul_le_mul_of_nonneg_left hm
      (show 0 ≤ (k : ℝ) * (h - 2 * (k : ℝ) + 2) * d by positivity)
    have hs := mul_le_mul_of_nonneg_left hlower (sub_nonneg.mpr hwideR)
    unfold r40LevLeft r40LevRight r40WidthLong
    linarith only [hs, hmass]
  · right
    apply hw.trans_le
    have hshortR : (h : ℝ) ≤ 4 * k := by exact_mod_cast hshort.le
    have hmass := mul_le_mul_of_nonneg_left hm
      (show 0 ≤ ((h : ℝ) - 2 * k) * (k + 1) * d by positivity)
    have hs := mul_le_mul_of_nonpos_left hupper (sub_nonpos.mpr hshortR)
    unfold r40LevLeft r40LevRight r40WidthParameter
    linarith only [hs, hmass]
  · right
    apply hw.trans_le
    have hshortR : (h : ℝ) ≤ 4 * k := by exact_mod_cast hshort.le
    have hm' := mul_le_mul_of_nonneg_left hm
      (show 0 ≤ 2 * (k : ℝ) * (k + 1) * d by positivity)
    have hs := mul_le_mul_of_nonpos_left hspan (sub_nonpos.mpr hshortR)
    unfold r40LevLeft r40LevRight r40WidthSpan
    linarith only [hs, hm']

end Erdos361.Row16
