module

public import Erdos361.UpperBound.General.Windows
import Mathlib.Tactic.Linarith

/-! # The three reverse-window lengths for the upper-cutoff rank range -/

@[expose] public section

open Filter

namespace Erdos361.Row10

/-- A trim of the top cutoff and a vanishing bottom prefix leave only reversed pairs. -/
private theorem trimmed_rank_windows {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c δ : ℝ} (hP : StandingProfile l S P a) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hc' : c ≤ 1 / 2) (hcap : WindowPairCapUpTo P a c) (K : ℕ) (hδ : 0 ≤ δ)
    (hbottom : c - δ - (K : ℝ) * a ≤ a)
    (hbudget : 4 * (c - δ) - 1 ≤ (2 * (K : ℝ) - 1) * a) :
    P c ≤ (K : ℝ) * a / 4 + δ := by
  have htop : c - δ ≤ c := by linarith
  have hpair := reverseWindowsUpTo hP.toIsProfile ha hc hcap (c - δ) K htop
    (by linarith) hbudget
  rw [← windowTelescoping hP (c - δ) K hbottom] at hpair
  linarith [Shared.profile_sub_le hP.toIsProfile htop]

/-- On the minimum-scale interval from `2/25` to the ramp, a half-period pair cap
implies the ramp bound, using six, five or four reverse windows. -/
theorem profile_le_of_rank_pairCap {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile l S P a) (hc : 9 / 22 ≤ c)
    (hc' : c ≤ 17 / 36) (ha : 2 / 25 ≤ a) (ha' : a ≤ (2 * c - 1 / 4) / 5)
    (hcap : WindowPairCapUpTo P a c) : P c ≤ (2 * c - 1 / 4) / 5 := by
  let R := (2 * c - 1 / 4) / 5
  let G := c - 1 / 4 - R
  have hK (K : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (hb : c - δ - (K : ℝ) * a ≤ a)
      (hB : 4 * (c - δ) - 1 ≤ (2 * (K : ℝ) - 1) * a) (hR : (K : ℝ) * a / 4 + δ ≤ R) :
      P c ≤ R :=
    (trimmed_rank_windows hP (by linarith) (by linarith) (by linarith) hcap K hδ hb hB).trans hR
  by_cases h6 : a ≤ G
  · apply hK 6 (max 0 (c - 1 / 4 - 11 * a / 4)) (le_max_left _ _)
    all_goals dsimp [G, R] at *; simp only [max_def]; split_ifs <;> norm_num at * <;> linarith
  by_cases h5 : a ≤ 4 * R / 5
  · apply hK 5 (max 0 (c - 1 / 4 - 9 * a / 4)) (le_max_left _ _)
    all_goals dsimp [G, R] at *; simp only [max_def]; split_ifs <;> norm_num at * <;> linarith
  · apply hK 4 (max 0 (c - 1 / 4 - 7 * a / 4)) (le_max_left _ _)
    all_goals dsimp [G, R] at *; simp only [max_def]; split_ifs <;> norm_num at * <;> linarith

end Erdos361.Row10
