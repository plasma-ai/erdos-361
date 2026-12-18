module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row6.PairCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 6 by window pieces

On `[1/24, 2/21]` the window bounds at the least period, with the pair cap, close seventeen
closed ranges (M1–M17, with `Row6.profile_le_twoTwentyFirsts` at the endpoint): `K` windows at
the cutoff, `K` windows at `τ = 10a` with the shell reflected in `n - 3x_n`, `K` windows at
the clipped cutoff `τ = (1 + (2K - 1)a)/4` with the plain shell or the shell reflected in
`n - 2x_n`, and staggered pairs. Each bound is at most `3/28`, with equality only at the ends
of the ranges, which strict excess excludes. -/

@[expose] public section

namespace Erdos361.Row6

/-- `K` windows at the clipped cutoff `τ = (1 + (2K - 1)a)/4 ≤ s`, with the plain shell and
with the shell reflected in `n - 2x_n`. -/
private theorem clippedWindows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a) (hcap : WindowPairCap P a) (K : ℕ)
    (hK : 1 ≤ K) (hτ : (1 + (2 * (K : ℝ) - 1) * a) / 4 ≤ 37 / 84)
    (hbottom : (1 + (2 * (K : ℝ) - 1) * a) / 4 ≤ ((K : ℝ) + 1) * a) :
    P (37 / 84) ≤ (K : ℝ) * a / 4 + (37 / 84 - (1 + (2 * (K : ℝ) - 1) * a) / 4) ∧
      P (37 / 84) ≤ (K : ℝ) * a / 4 + max ((1 - 2 * a) / 2 - (1 + (2 * (K : ℝ) - 1) * a) / 4)
        (37 / 84 - (1 - 2 * a) / 2) := by
  have hmin : min (37 / 84 : ℝ) ((1 + (2 * (K : ℝ) - 1) * a) / 4) =
      (1 + (2 * (K : ℝ) - 1) * a) / 4 := min_eq_right hτ
  obtain ⟨-, hshell, hrefl⟩ := overlappingWindows hP ha hcap (37 / 84) K hK (by norm_num)
    (by norm_num) (by rw [hmin]; exact hbottom)
  have h₂ := hrefl 2
  dsimp only at hshell h₂
  rw [hmin] at hshell h₂
  push_cast at h₂
  exact ⟨hshell, h₂⟩

/-- **Row 6 by window pieces.** On multiples of `4620`, every least scale in the seventeen
ranges of the window pieces gives `P(37/84) ≤ 3/28`. -/
theorem profile_le_windowPieces {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha : (1 / 24 ≤ a ∧ a ≤ 3 / 70) ∨ (11 / 259 ≤ a ∧ a ≤ 1 / 23) ∨
      (1 / 23 ≤ a ∧ a ≤ 16 / 357) ∨ (16 / 357 ≤ a ∧ a ≤ 1 / 21) ∨
      (1 / 21 ≤ a ∧ a ≤ 16 / 315) ∨ (16 / 315 ≤ a ∧ a ≤ 3 / 56) ∨
      (1 / 18 ≤ a ∧ a ≤ 16 / 273) ∨ (16 / 273 ≤ a ∧ a ≤ 3 / 49) ∨
      (4 / 63 ≤ a ∧ a ≤ 1 / 15) ∨ (1 / 15 ≤ a ∧ a ≤ 16 / 231) ∨
      (16 / 231 ≤ a ∧ a ≤ 1 / 14) ∨ (1 / 14 ≤ a ∧ a ≤ 2 / 27) ∨
      (19 / 252 ≤ a ∧ a ≤ 23 / 294) ∨ (4 / 49 ≤ a ∧ a ≤ 1 / 12) ∨
      (1 / 12 ≤ a ∧ a ≤ 16 / 189) ∨ (16 / 189 ≤ a ∧ a ≤ 3 / 35) ∨
      (19 / 210 ≤ a ∧ a ≤ 23 / 252)) :
    P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  have ha₀ : 1 / 24 ≤ a := by
    rcases ha with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      linarith [h.1]
  have hcap := leastWindowPairCap hP hclass hexcess (by linarith)
  have hpos : 0 < a := by linarith
  -- `K` windows at the cutoff.
  have hcut (K : ℕ) (hbottom : 37 / 84 ≤ ((K : ℝ) + 1) * a)
      (hbudget : 4 * (37 / 84) - 1 ≤ (2 * (K : ℝ) - 1) * a) :
      P (37 / 84) ≤ (K : ℝ) * a / 4 :=
    windowBound hP hpos.le hcap (37 / 84) K (by linarith) hbottom hbudget
  rcases ha with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · -- M1: ten windows at the cutoff.
    have hb := hcut 10 (by push_cast; linarith) (by push_cast; linarith)
    push_cast at hb
    linarith [h.2]
  · -- M2: nine windows at `10a`, with the shell reflected in `n - 3x_n`.
    have hτ := windowBound hP hpos.le hcap (10 * a) 9 (by linarith [h.2])
      (by push_cast; linarith) (by push_cast; linarith [h.2])
    have hshell := reflectedShell_minimum hP hpos 3 (t := 10 * a) (s := 37 / 84) (by linarith)
      (by linarith [h.2])
    push_cast at hτ hshell
    have hmax : max ((1 - 3 * a) / 2 - 10 * a) (37 / 84 - (1 - 3 * a) / 2) ≤ 3 / 28 - 9 * a / 4 :=
      max_le (by linarith [h.1]) (by linarith [h.2])
    linarith
  · -- M3: nine windows at the clipped cutoff, with the shell.
    have hb := (clippedWindows hP hpos hcap 9 (by norm_num) (by push_cast; linarith [h.2])
      (by push_cast; linarith [h.1])).1
    push_cast at hb
    linarith [h.1]
  · -- M4: nine windows at the cutoff.
    have hb := hcut 9 (by push_cast; linarith [h.1]) (by push_cast; linarith [h.1])
    push_cast at hb
    linarith [h.2]
  · -- M5: eight windows at the clipped cutoff, with the shell.
    have hb := (clippedWindows hP hpos hcap 8 (by norm_num) (by push_cast; linarith [h.2])
      (by push_cast; linarith [h.1])).1
    push_cast at hb
    linarith [h.1]
  · -- M6: eight windows at the cutoff.
    have hb := hcut 8 (by push_cast; linarith [h.1]) (by push_cast; linarith [h.1])
    push_cast at hb
    linarith [h.2]
  · -- M7: seven windows at the clipped cutoff, with the shell.
    have hb := (clippedWindows hP hpos hcap 7 (by norm_num) (by push_cast; linarith [h.2])
      (by push_cast; linarith [h.1])).1
    push_cast at hb
    linarith [h.1]
  · -- M8: seven windows at the cutoff.
    have hb := hcut 7 (by push_cast; linarith [h.1]) (by push_cast; linarith [h.1])
    push_cast at hb
    linarith [h.2]
  · -- M9: six windows at the clipped cutoff, with the shell reflected in `n - 2x_n`.
    have hb := (clippedWindows hP hpos hcap 6 (by norm_num) (by push_cast; linarith [h.2])
      (by push_cast; linarith [h.1])).2
    push_cast at hb
    have hmax : max ((1 - 2 * a) / 2 - (1 + (2 * 6 - 1) * a) / 4) (37 / 84 - (1 - 2 * a) / 2) ≤
        3 / 28 - 6 * a / 4 := max_le (by linarith [h.1]) (by linarith [h.2])
    linarith
  · -- M10: six windows at the clipped cutoff, with the shell.
    have hb := (clippedWindows hP hpos hcap 6 (by norm_num) (by push_cast; linarith [h.2])
      (by push_cast; linarith [h.1])).1
    push_cast at hb
    linarith [h.1]
  · -- M11: six windows at the cutoff.
    have hb := hcut 6 (by push_cast; linarith [h.1]) (by push_cast; linarith [h.1])
    push_cast at hb
    linarith [h.2]
  · -- M12: five windows at the clipped cutoff, with the shell reflected in `n - 2x_n`.
    have hb := (clippedWindows hP hpos hcap 5 (by norm_num) (by push_cast; linarith [h.2])
      (by push_cast; linarith [h.1])).2
    push_cast at hb
    have hmax : max ((1 - 2 * a) / 2 - (1 + (2 * 5 - 1) * a) / 4) (37 / 84 - (1 - 2 * a) / 2) ≤
        3 / 28 - 5 * a / 4 := max_le (by linarith [h.1]) (by linarith [h.2])
    linarith
  · -- M13: staggered pairs with `(K, j) = (5, 2)`.
    have hb := staggeredWindows hP hpos hcap (37 / 84) 5 2 (by norm_num) (by norm_num)
      (by push_cast; linarith [h.1])
    push_cast at hb
    have hmax := max_le (show 5 * a / 4 ≤ 3 / 28 by linarith [h.2])
      (max_le (show 37 / 84 / 2 - 1 / 4 + (5 + 2) * a / 4 ≤ 3 / 28 by linarith [h.2])
        (show 37 / 84 / 2 - (5 + 2 - 1) * a / 4 ≤ 3 / 28 by linarith [h.1]))
    linarith
  · -- M14: four windows at the clipped cutoff, with the shell reflected in `n - 2x_n`.
    have hb := (clippedWindows hP hpos hcap 4 (by norm_num) (by push_cast; linarith [h.2])
      (by push_cast; linarith [h.1])).2
    push_cast at hb
    have hmax : max ((1 - 2 * a) / 2 - (1 + (2 * 4 - 1) * a) / 4) (37 / 84 - (1 - 2 * a) / 2) ≤
        3 / 28 - 4 * a / 4 := max_le (by linarith [h.1]) (by linarith [h.2])
    linarith
  · -- M15: five windows at the clipped cutoff, with the shell.
    have hb := (clippedWindows hP hpos hcap 5 (by norm_num) (by push_cast; linarith [h.2])
      (by push_cast; linarith [h.1])).1
    push_cast at hb
    linarith [h.1]
  · -- M16: five windows at the cutoff.
    have hb := hcut 5 (by push_cast; linarith [h.1]) (by push_cast; linarith [h.1])
    push_cast at hb
    linarith [h.2]
  · -- M17: staggered pairs with `(K, j) = (4, 2)`.
    have hb := staggeredWindows hP hpos hcap (37 / 84) 4 2 (by norm_num) (by norm_num)
      (by push_cast; linarith [h.1])
    push_cast at hb
    have hmax := max_le (show 4 * a / 4 ≤ 3 / 28 by linarith [h.2])
      (max_le (show 37 / 84 / 2 - 1 / 4 + (4 + 2) * a / 4 ≤ 3 / 28 by linarith [h.2])
        (show 37 / 84 / 2 - (4 + 2 - 1) * a / 4 ≤ 3 / 28 by linarith [h.1]))
    linarith

end Erdos361.Row6
