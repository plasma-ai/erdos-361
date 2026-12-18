module

public import Erdos361.UpperBound.Rows.Row25.UpperRatioPure
public import Erdos361.UpperBound.Rows.Row25.UpperRatioWords
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row25.HighMixedRows
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Common inequalities of the direct upper-ratio cells -/

@[expose] public section

open Filter

namespace Erdos361.Row25

open Shared Certificates.Row25High

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The first two windows below the top are one sixfold comparison at period twice the minimum.
The restored part above its budgeted cutoff costs at most its width. -/
theorem upperRatio_adjacent_le (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 1 / 24 ≤ a) (ha' : a ≤ 1 / 10) (hs : 4 * a ≤ s) :
    windowMass P a (s - a) + windowMass P a (s - 2 * a) ≤
      max (a / 3) (s - a - 1 / 6) := by
  have ha₀ : 0 < a := by linarith
  let t := min (s - a) ((1 + 2 * a) / 6)
  let δ := s - a - t
  have hδ : 0 ≤ δ := sub_nonneg.mpr (min_le_left _ _)
  have ht : 2 * a ≤ t := le_min (by linarith) (by linarith)
  have hupper : t ≤ (1 + 2 * a) / 6 := min_le_right _ _
  have hy := high_groupPeriod hP ha₀ (by decide : 0 < (2 : ℕ))
  have hp := upperRatio_sixfold hP hdiv hy (by linarith)
    (show ((2 : ℕ) : ℝ) * a ≤ t by exact ht)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  have hp' : windowMass P (2 * a) t ≤ a / 3 := by
    push_cast at hp
    linarith
  have hw := high_block_le_of_trim hP (t := s - a) hδ 2 (by
    have heq : s - a - δ = t := by dsimp [δ]; ring
    simpa only [heq, Nat.cast_ofNat] using hp')
  have hsum := high_group_eq_window P s a 1 2
  have hsum' : windowMass P a (s - a) + windowMass P a (s - 2 * a) =
      windowMass P (2 * a) (s - a) := by
    simpa [Finset.sum_range_succ, one_add_one_eq_two] using hsum
  rw [hsum']
  push_cast at hw
  rcases le_total (s - a) ((1 + 2 * a) / 6) with h | h
  · have hδ' : δ = 0 := by simp [δ, t, min_eq_left h]
    linarith only [hw, hδ', le_max_left (a / 3) (s - a - 1 / 6)]
  · have hδ' : δ = s - a - (1 + 2 * a) / 6 := by simp [δ, t, min_eq_right h]
    linarith only [hw, hδ', le_max_right (a / 3) (s - a - 1 / 6)]

/-- The rank sum in the fixed quotient of four top slots and one shorter slot. -/
theorem HighMixedRanks.four_plus_one {e r b : ℕ} (R : HighMixedRanks e 4 1 r b) :
    4 * r + b ≤ e + 3 := by
  have := R.full
  have := R.rank_pos
  have := R.rank_nested
  omega

/-- The alternative bound for the outer pair. In the fixed-order case the shorter
window costs its rank times its host, while the longer window uses its whole period. -/
theorem upperRatio_outer_le (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 4620 ∣ n)
    (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) (ha : 1 / 40 ≤ a) (hsa : 4 * a ≤ s)
    (hexcess : bound s < P s) (hbudget : 5 * s - 3 * a < 1 + a)
    {l u W C : ℝ} (hl : 0 ≤ l) (hla : l ≤ a) (hau : a ≤ u) (hW : 0 < W)
    (hhost : min a (s - 4 * a) ≤ W) (hc : windowMass P a (s - 3 * a) ≤ C) :
    windowMass P a s + windowMass P a (s - 3 * a) ≤
      max (u / 4 + 3 * C / 4) (67 * u / 256 + max 0 (1 - l / (4 * W)) * C) := by
  have ha₀ : 0 < a := by linarith
  let m₀ := windowMass P a s
  let m₃ := windowMass P a (s - 3 * a)
  have hnest : s - 3 * a ≤ s := by linarith
  have hslot : a ≤ s - 3 * a := by linarith
  have hm₃ : 0 ≤ m₃ := by
    have hy := leastPositive_actualPeriod hP ha₀
    exact ((windowMassBounds U S P _ a hP.toIsProfile hy).2.2 _).1
  rcases high_mixedWord hP hdiv ha₀ hslot hnest (h := 4) (k := 1) (by decide) (by decide)
    (by push_cast; linarith only [hbudget]) with hg | ⟨e, r, b, R, h₀, h₃, hfloor⟩
  · have h := hg.1
    push_cast at h
    linarith only [h, hau, hc, le_max_left (u / 4 + 3 * C / 4)
      (67 * u / 256 + max 0 (1 - l / (4 * W)) * C)]
  have he₆₄ := hfloor hs hs' ha hexcess (by decide)
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr R.order_pos
  have heR₆₄ : (64 : ℝ) ≤ e := by exact_mod_cast he₆₄
  have h₀' : m₀ * e ≤ (r : ℝ) * a :=
    h₀.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg r))
  have h₃' : m₃ * e ≤ (b : ℝ) * W := by
    rw [show s - 3 * a - a = s - 4 * a by ring] at h₃
    exact h₃.trans (mul_le_mul_of_nonneg_left hhost (Nat.cast_nonneg b))
  have h₃'' : (l / W * m₃) * e ≤ (b : ℝ) * a := by
    have hp := mul_le_mul_of_nonneg_left h₃' (div_nonneg hl hW.le)
    have heq : l / W * ((b : ℝ) * W) = (b : ℝ) * l := by
      rw [mul_comm (b : ℝ) W, ← mul_assoc, div_mul_cancel₀ _ hW.ne', mul_comm]
    rw [heq] at hp
    exact (by calc
      l / W * m₃ * e = l / W * (m₃ * e) := by ring
      _ ≤ (b : ℝ) * l := hp
      _ ≤ (b : ℝ) * a := mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg b))
  have hrank : 4 * (r : ℝ) + b ≤ e + 3 := by exact_mod_cast R.four_plus_one
  have hscale : (e + 3 : ℝ) * a ≤ (67 / 64 : ℝ) * e * u := by
    have he' : (e : ℝ) + 3 ≤ (67 / 64 : ℝ) * e := by linarith
    exact (mul_le_mul_of_nonneg_right he' ha₀.le).trans
      (mul_le_mul_of_nonneg_left hau (by positivity))
  have hsum : 4 * m₀ + l / W * m₃ ≤ (67 / 64 : ℝ) * u := by
    apply (mul_le_mul_iff_of_pos_right heR).mp
    nlinarith only [h₀', h₃'', hscale, mul_le_mul_of_nonneg_right hrank ha₀.le]
  have hfinish : (1 - l / (4 * W)) * m₃ ≤ max 0 (1 - l / (4 * W)) * C := by
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hm₃).trans
      (mul_le_mul_of_nonneg_left hc (le_max_left _ _))
  have heq : l / (4 * W) = l / W / 4 := by ring
  apply le_trans _ (le_max_right _ _)
  change m₀ + m₃ ≤ 67 * u / 256 + max 0 (1 - l / (4 * W)) * C
  rw [heq]
  rw [heq] at hfinish
  nlinarith only [hsum, hfinish]

end Erdos361.Row25
