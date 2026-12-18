module

public import Erdos361.UpperBound.Rows.Row25.UpperRatioRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Four intact slots and a trimmed shorter slot -/

@[expose] public section

open Filter

namespace Erdos361.Row25

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The actual order floor gives the uniform cap for four top slots and a shorter slot. -/
theorem upperRatio_strict_mixed (hP : StandingProfile U S P a)
    (hdiv : ∀ᶠ n in U, 4620 ∣ n) (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (ha : 1 / 40 ≤ a) (hexcess : bound s < P s) {v : ℝ} (hav : a ≤ v) (hvs : v ≤ s)
    (hbudget : 4 * s + v < 1 + a) :
    4 * windowMass P a s + windowMass P a v ≤ 67 * a / 64 := by
  have ha₀ : 0 < a := by linarith
  rcases high_mixedWord hP hdiv ha₀ hav hvs (h := 4) (k := 1) (by decide) (by decide)
    (by simpa using hbudget) with hg | ⟨e, r, b, R, h₀, h₁, hfloor⟩
  · have h := hg.1
    push_cast at h
    linarith only [h, ha₀]
  have he₆₄ := hfloor hs hs' ha hexcess (by decide)
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr R.order_pos
  have heR₆₄ : (64 : ℝ) ≤ e := by exact_mod_cast he₆₄
  have h₀' := h₀.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg r))
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg b))
  have hrank : 4 * (r : ℝ) + b ≤ e + 3 := by exact_mod_cast R.four_plus_one
  have he' : (e : ℝ) + 3 ≤ 67 * e / 64 := by linarith
  apply (mul_le_mul_iff_of_pos_right heR).mp
  nlinarith only [h₀', h₁', mul_le_mul_of_nonneg_right hrank ha₀.le,
    mul_le_mul_of_nonneg_right he' ha₀.le]

/-- The shorter window through `s - 2a` can be trimmed down to the budget for the five-slot
word. The four top slots retain their order floor, and restored sites cost their width. -/
theorem upperRatio_trimmed_mixed (hP : StandingProfile U S P a)
    (hdiv : ∀ᶠ n in U, 4620 ∣ n) (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (ha : 1 / 40 ≤ a) (hsa : 4 * a ≤ s) (hexcess : bound s < P s) :
    4 * windowMass P a s + windowMass P a (s - 2 * a) ≤
      67 * a / 64 + max 0 (5 * s - 1 - 3 * a) := by
  let v := s - 2 * a
  let δ := max 0 (5 * s - 1 - 3 * a)
  have hδ : 0 ≤ δ := le_max_left _ _
  have hfit : 5 * s - 1 - 3 * a ≤ δ := le_max_right _ _
  have hv : a < v - δ := by
    have hh : δ < v - a := max_lt (by dsimp [v]; linarith) (by dsimp [v]; linarith)
    linarith only [hh]
  change 4 * windowMass P a s + windowMass P a v ≤ 67 * a / 64 + δ
  by_contra! hbad
  obtain ⟨ε, hε, hεlt⟩ := exists_between (lt_min (sub_pos.mpr hv) (sub_pos.mpr hbad))
  have hεv := hεlt.trans_le (min_le_left _ _)
  have hεbad := hεlt.trans_le (min_le_right _ _)
  have ht : a ≤ v - δ - ε := by linarith only [hεv]
  have hz : v - δ - ε ≤ v := by linarith only [hδ, hε]
  have hb := upperRatio_strict_mixed hP hdiv hs hs' ha hexcess ht
    (by dsimp [v] at hz; linarith only [hz, ha]) (by dsimp [v]; linarith only [hfit, hε])
  have hrestore := profile_sub_le hP.toIsProfile hz
  have hmon := profile_monotone hP.toIsProfile (show v - δ - ε - a ≤ v - a by linarith only [hz])
  unfold windowMass at hb hbad hεbad
  linarith only [hb, hrestore, hmon, hεbad, hδ, hε]

end Erdos361.Row25
