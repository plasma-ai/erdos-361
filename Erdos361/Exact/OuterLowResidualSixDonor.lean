module

public import Erdos361.Exact.OuterLowResidualSixDonorBlocks
import Erdos361.UpperBound.General.JoinStrips
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-! # Strict bound near half the sixth join -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

set_option maxHeartbeats 600000 in
/-- Twelve summands exclude product two. Among the five reflected
intervals only the first two can leave a gap between them. -/
theorem outer_low_six_donor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (hd : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (ha : 33 / 448 ≤ a) (hb : a ≤ 9 / 112) (hc : P (9 / 56) ≤ a / 6 + P (9 / 56 - a)) :
    P (9 / 56) < 1 / 56 := by
  by_contra! hm
  have hp : 1 / 56 - a / 6 ≤ P (9 / 56 - a) := by linarith
  obtain ⟨w, hpw, hw, hgap⟩ := outer_low_donor_blocks (c := 9 / 56 - a) hP
    (hd.mono fun _ hn => (by decide : 2 ∣ 420).trans hn)
    (by linarith) (by linarith) (by linarith) (by linarith) 12 (by decide) (by decide) (by
      intro w hw₁ hw₂
      norm_num
      constructor <;> linarith only [ha, hp, hw₁, hw₂])
  let L (h m : ℝ) := (1 - h * a - (h - 2) * w - 2 * P (9 / 56 - a)) / m
  let R (h m : ℝ) := (1 - h * a - 2 * w + 2 * P (9 / 56 - a)) / m
  change ∀ h m : ℕ, 2 ≤ h → 0 < m → P (R h m) ≤ P (L h m) at hgap
  have h₈ := hgap 8 4 (by decide) (by decide)
  have h₁₀ := hgap 10 2 (by decide) (by decide)
  have h₁₁ := hgap 11 1 (by decide) (by decide)
  have h₉ := hgap 9 2 (by decide) (by decide)
  have h₇ := hgap 7 3 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at h₈ h₁₀ h₁₁ h₉ h₇
  have hoverlap : L 11 1 ≤ R 10 2 ∧ L 9 2 ≤ R 11 1 ∧ L 7 3 ≤ R 9 2 := by
    dsimp only [L, R]
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [ha, hp, hpw, hw]
  have hbound : P (9 / 56 - a) + max 0 (L 8 4 - (9 / 56 - a)) +
      max 0 (L 10 2 - R 8 4) + max 0 (9 / 56 - R 7 3) < 1 / 56 := by
    simp only [L, R, max_def]
    split_ifs <;> linarith only [ha, hp, hpw, hw]
  have hmono := Shared.profile_monotone hP.toIsProfile
  have hsub := hP.toIsProfile.sub_le_max
  linarith only [hm, hbound, h₈, h₁₀, h₁₁, h₉, h₇, hmono hoverlap.1, hmono hoverlap.2.1,
    hmono hoverlap.2.2, hsub (9 / 56 - a) (L 8 4), hsub (R 8 4) (L 10 2), hsub (R 7 3) (9 / 56)]

end Erdos361.Reciprocal
