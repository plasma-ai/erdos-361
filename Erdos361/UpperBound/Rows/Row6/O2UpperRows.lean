module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row6.Mid
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Profile rows for the upper small-donor cells

The localized certificates use the least-period pair cap, the two repeated-slot triples,
reflections about translates of the target, and the site and donor bounds. -/

@[expose] public section

open Filter

namespace Erdos361.Row6

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The cost of the repeated-slot triple when `W` bounds the clipped repeated-slot width. -/
noncomputable def repeatedSlotCost (Y : ℝ) (j : ℕ) (u v W : ℝ) : ℝ :=
  ((1 - 2 * j) * Y + j * W + j * (u - (1 - j * u - (3 - j) * v + 2 * Y))) / (j + 1)

/-- The repeated-slot triple using a chosen upper bound for the repeated window width. -/
theorem o2_repeatedSlotTriple (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    {y : ℕ → ℕ} {Y : ℝ} (hy : IsActualPeriod U S y Y) {j : ℕ} (hj : j = 1 ∨ j = 2)
    {u v W : ℝ} (hu : a ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v)
    (hbud : j * u + (3 - j) * v ≤ 1 + Y) (hbud' : j = 2 → 2 * v ≤ 1 + Y)
    (hW : min Y (u - a) ≤ W) :
    (3 - j) * windowMass P Y v + j * windowMass P Y u ≤ Y + max 0 (repeatedSlotCost Y j u v W) / 8 := by
  have h := repeatedSlotTriple U S P a y Y u v j hP h420 hy hj hu hu' hv hbud hbud'
  have hdiv : 0 ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hmul := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg (α := ℝ) j)
  have hmax :
      max 0 (((1 - 2 * j) * Y + j * min Y (u - a) +
        j * (u - (1 - j * u - (3 - j) * v + 2 * Y))) / (j + 1)) ≤ max 0 (repeatedSlotCost Y j u v W) := by
    apply max_le_max le_rfl
    unfold repeatedSlotCost
    exact div_le_div_of_nonneg_right (by linarith only [hmul]) hdiv
  linarith only [h, div_le_div_of_nonneg_right hmax (by norm_num : (0 : ℝ) ≤ 8)]

/-- The physical inequalities used by the localized small-donor certificates. -/
structure O2UpperRows (P : ℝ → ℝ) (a : ℝ) : Prop where
  monotone : ∀ u v : ℝ, u ≤ v → P u - P v ≤ 0
  lip : ∀ u v : ℝ, u ≤ v → P v - P u ≤ v - u
  nonneg : ∀ u : ℝ, -P u ≤ 0
  site : ∀ u : ℝ, P u ≤ max 0 (u - a)
  donor : ∀ u : ℝ, u ≤ 37 / 84 - 3 * a → P u ≤ (37 / 84 - 4 * a) / 8
  pair : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
    windowMass P a u + windowMass P a v ≤ a / 2 + max 0 (u + v - (1 + a) / 2)
  reflect : ∀ (j : ℕ) (u v : ℝ), 0 ≤ u → u ≤ v → 0 ≤ 1 - j * a - v →
    P v - P u + (P (1 - j * a - u) - P (1 - j * a - v)) ≤ v - u
  repeated : ∀ (j : ℕ) (u v : ℝ), (j = 1 ∨ j = 2) → a ≤ u → u ≤ 1 → 0 ≤ v →
    j * u + (3 - j) * v ≤ 1 + a → (j = 2 → 2 * v ≤ 1 + a) →
    (3 - j) * windowMass P a v + j * windowMass P a u ≤ a + max 0 (repeatedSlotCost a j u v a) / 8

/-- All localized rows hold under strict excess and the small-donor bound. -/
theorem o2_upper_rows (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha : 1 / 25 ≤ a) (hexcess : 3 / 28 < P (37 / 84))
    (hp : P (37 / 84 - 3 * a) ≤ (37 / 84 - 4 * a) / 8) : O2UpperRows P a := by
  have ha₀ : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP ha₀
  have h420 := hclass.mono fun n hn => (by norm_num : 420 ∣ 4620).trans hn
  refine ⟨fun u v h => sub_nonpos.mpr (profile_monotone hP.toIsProfile h),
    fun u v h => profile_sub_le hP.toIsProfile h, fun u => neg_nonpos.mpr (profile_nonneg hP.toIsProfile u),
    ?_, fun u h => (profile_monotone hP.toIsProfile h).trans hp, pairTrim hP hclass hexcess ha, ?_, ?_⟩
  · intro u
    rcases le_or_gt u a with h | h
    · rw [profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale u h]
      exact le_max_left _ _
    · have hz := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale a le_rfl
      have hsite := profile_sub_le hP.toIsProfile h.le
      rw [hz, sub_zero] at hsite
      exact hsite.trans (le_max_right _ _)
  · intro j u v hu huv hv
    have h := reflectRow hP.toIsProfile hP.omits hx (h := 1) le_rfl j
      (bot := u) (top := v) (b := 1 - j * a - v) (t := 1 - j * a - u) hu huv hv (by linarith)
    simp only [Nat.cast_one, one_mul] at h
    rw [show 1 - (v + j * a) - (1 - j * a - v) = 0 by ring,
      show 1 - j * a - u - 1 + (u + j * a) = 0 by ring] at h
    simp only [max_self, add_zero] at h
    linarith
  · intro j u v hj hu hu' hv hbud hbud'
    exact o2_repeatedSlotTriple hP h420 hx hj hu hu' hv hbud hbud' (min_le_left _ _)

end Erdos361.Row6
