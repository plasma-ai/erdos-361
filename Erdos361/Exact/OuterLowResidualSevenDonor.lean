module

public import Erdos361.Exact.OuterLowResidualSixDonorBlocks
import Erdos361.UpperBound.General.JoinStrips
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-! # Strict bound near half the seventh join -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

set_option maxHeartbeats 600000 in
/-- Fourteen summands exclude the product-two endpoint at 7/108.
The last two of the three reflected intervals overlap. -/
theorem outer_low_seven_donor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (hd : ∀ᶠ n : ℕ in U, 840 ∣ n)
    (ha : 7 / 108 ≤ a) (hb : a ≤ 5 / 72) (hc : P (5 / 36) ≤ a / 7 + P (5 / 36 - a)) :
    P (5 / 36) < 1 / 72 := by
  by_contra! hm
  have hp : 1 / 72 - a / 7 ≤ P (5 / 36 - a) := by linarith
  obtain ⟨w, hpw, hw, hgap⟩ := outer_low_donor_blocks (c := 5 / 36 - a) hP
    (hd.mono fun _ hn => (by decide : 2 ∣ 840).trans hn)
    (by linarith) (by linarith) (by linarith) (by linarith) 14 (by decide) (by decide) (by
      intro w hw₁ hw₂
      norm_num
      constructor <;> linarith only [ha, hp, hw₁, hw₂])
  let L (h m : ℝ) := (1 - h * a - (h - 2) * w - 2 * P (5 / 36 - a)) / m
  let R (h m : ℝ) := (1 - h * a - 2 * w + 2 * P (5 / 36 - a)) / m
  change ∀ h m : ℕ, 2 ≤ h → 0 < m → P (R h m) ≤ P (L h m) at hgap
  have h₁₁ := hgap 11 3 (by decide) (by decide)
  have h₁₃ := hgap 13 1 (by decide) (by decide)
  have h₉ := hgap 9 3 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at h₁₁ h₁₃ h₉
  have hoverlap : L 9 3 ≤ R 13 1 := by
    dsimp only [L, R]
    linarith only [ha, hp, hpw, hw]
  have hbound : P (5 / 36 - a) + max 0 (L 11 3 - (5 / 36 - a)) +
      max 0 (L 13 1 - R 11 3) + max 0 (5 / 36 - R 9 3) < 1 / 72 := by
    simp only [L, R, max_def]
    split_ifs <;> linarith only [ha, hp, hpw, hw]
  have hsub := hP.toIsProfile.sub_le_max
  linarith only [hm, hbound, h₁₁, h₁₃, h₉, Shared.profile_monotone hP.toIsProfile hoverlap,
    hsub (5 / 36 - a) (L 11 3), hsub (R 11 3) (L 13 1), hsub (R 9 3) (5 / 36)]

end Erdos361.Reciprocal
