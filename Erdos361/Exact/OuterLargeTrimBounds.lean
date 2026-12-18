module

public import Erdos361.UpperBound.Outer.Bands.PhysicalTrim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict estimates for the outer Lev interval

The scalar certificate gives a strict quadratic inequality at the
join. Its slack allows a slight reduction of the reference density
in the reserve argument, even when the prefix mass equals the bound.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Transfer the strict scalar test at the join to the whole band. -/
theorem outer_trim_quadratic {k : ℕ} {a A s θ : ℝ}
    (hl : 1 / ((k : ℝ) + 1) ≤ s) (hu : s ≤ 1 / 18)
    (hA : 2 * bandBaseline k ≤ A) (hAa : A ≤ a) (has : a ≤ s) (hθ : θ ≤ 3 / 2)
    (hq : 2 * (k : ℝ) + 4 < (A / bandBaseline k) ^ 2 - θ * (A / bandBaseline k)) :
    s ^ 2 - (1 + s) * bandBase k s + θ * a * bandBase k s < a ^ 2 := by
  have hD : 0 < bandBaseline k := by unfold bandBaseline; positivity
  have hJ : bandJoin k ^ 2 - (1 + bandJoin k) * bandBaseline k =
      (2 * (k : ℝ) + 4) * bandBaseline k ^ 2 := by
    unfold bandJoin bandBaseline
    field_simp
    ring
  have hcost : ((A / bandBaseline k) ^ 2 - θ * (A / bandBaseline k)) * bandBaseline k ^ 2 =
      A ^ 2 - θ * A * bandBaseline k := by
    field_simp
  have hq' := mul_lt_mul_of_pos_right hq (sq_pos_of_pos hD)
  rw [hcost, ← hJ] at hq'
  have hslope : 1 / ((k : ℝ) + 1) + θ * a ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right hθ (show 0 ≤ a by linarith)]
  have hmono : 0 ≤ a + A - θ * bandBaseline k := by
    linarith [mul_le_mul_of_nonneg_right hθ hD.le]
  refine (bandTrimQuadratic_le_at_join hl hslope).trans_lt ?_
  nlinarith only [hq', mul_nonneg (sub_nonneg.mpr hAa) hmono]

/-- Failure of the arity bound forces a unit step when the spread
is a multiple of the prefix mass. It also forces width above a. -/
theorem outer_trim_sizes {k κ : ℕ} {a b s t : ℝ} (hk : 18 ≤ k)
    (hl : 1 / ((k : ℝ) + 1) ≤ s) (hu : s ≤ 1 / (k : ℝ))
    (ha : 0 ≤ a) (hb : b ≤ s) (htB : bandBase k s ≤ t) (ht : t ≤ b - a)
    (hκ : (κ : ℝ) * t ≤ b - a) (hfail : 1 < ((κ : ℝ) + 1) * (a + b + t)) :
    t < 2 * bandBase k s ∧ a < b - a := by
  let B := bandBase k s
  have hkR : (18 : ℝ) ≤ k := by exact_mod_cast hk
  have hB : 0 < B := (show 0 < bandBaseline k by unfold bandBaseline; positivity).trans_le
    (le_max_left _ _)
  have hs : 0 ≤ s := le_trans (by positivity) hl
  have hs' : s ≤ 1 / 18 := hu.trans (one_div_le_one_div_of_le (by norm_num) hkR)
  have hratio : s ^ 2 / B ≤ 441 / 380 :=
    (band_sq_div_base_le (by omega) hl hu).trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg ((k : ℝ) - 18)])
  rw [div_le_iff₀ hB] at hratio
  have hBs : B ≤ (1 / 18) ^ 2 :=
    (bandBase_le_sq (by omega) hl hu).trans (pow_le_pow_left₀ hs hs' 2)
  have hB₂ := mul_le_mul_of_nonneg_right hBs hB.le
  have hsB := mul_le_mul_of_nonneg_right hs' hB.le
  constructor
  · by_contra! h
    have h₁ := levTrim_arity_bound ha hb (show 0 < 2 * B by positivity) h ht hκ
    have h₂ : ((s + 2 * B) ^ 2 - a ^ 2) / (2 * B) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hratio, hB₂, hsB, sq_nonneg a, hB]
    linarith only [hfail, h₁, h₂]
  · by_contra! h
    have h₁ := levTrim_arity_bound ha (le_refl b) hB htB ht hκ
    have hb₀ : 0 ≤ b := by linarith
    have hsq : 4 * (b ^ 2 - a ^ 2) ≤ 3 * s ^ 2 := by
      nlinarith only [pow_le_pow_left₀ hb₀ hb 2,
        pow_le_pow_left₀ hb₀ (show b ≤ 2 * a by linarith) 2]
    have h₂ : ((b + B) ^ 2 - a ^ 2) / B ≤ 1 := by
      rw [div_le_iff₀ hB]
      nlinarith only [hratio, hB₂, hsB, hsq, hB, mul_le_mul_of_nonneg_right hb hB.le]
    linarith only [hfail, h₁, h₂]

/-- A strict quadratic margin replaces strict excess in the prefix mass. -/
theorem outer_trim_reserve {a b m s B θ : ℝ} {κ : ℕ}
    (ha : 0 ≤ a) (haB : B ≤ a) (hm : B ≤ m) (hm₂ : m < 2 * B)
    (hb : b ≤ s) (hs : s ≤ 1 / 18) (hba : a < b - a) (ht : m ≤ b - a) (hθ : 1 ≤ θ)
    (hκlo : (κ : ℝ) * m ≤ b - a) (hκhi : b - a ≤ ((κ : ℝ) + 1) * m)
    (hcost : 2 * a + m ≤ θ * (2 * (κ : ℝ) * m))
    (htrim : s ^ 2 - (1 + s) * B + θ * a * B < a ^ 2) :
    let Γ := (κ : ℝ) * (2 * (b - a) - ((κ : ℝ) + 1) * m)
    ∃ H : ℕ, 2 * κ ≤ H ∧ (H : ℝ) * a + Γ < 1 ∧ a < (H : ℝ) * (b - a) - 2 * Γ := by
  let g := a ^ 2 - (s ^ 2 - (1 + s) * B + θ * a * B)
  let δ := min (B - m / 2) (g / 2)
  have hg : 0 < g := sub_pos.mpr htrim
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ₁ : δ ≤ B - m / 2 := min_le_left _ _
  have hδ₂ : δ ≤ g / 2 := min_le_right _ _
  refine levTrim_reserveInterval (B := B - δ) ha (by linarith) (by linarith)
    (by linarith) (by linarith) hb hba ht hθ hκlo hκhi hcost ?_
  have hcoef : 0 ≤ 1 - s + θ * a := by
    linarith [mul_nonneg (by linarith : 0 ≤ θ) ha]
  unfold g at hδ₂
  nlinarith only [hδ₂, mul_nonneg hδ.le hcoef]

end Erdos361.Reciprocal
