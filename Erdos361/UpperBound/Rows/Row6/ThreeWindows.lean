module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.General.ThreeWindows
import Erdos361.UpperBound.Rows.Row6.PairCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 6 on `[37/336, 227/1932]` by three windows

`profile_le_of_threeWindowsLow` applies at `s = 37/84` and `B = 3/28` from the quarter point
`a = s/4` up to `227/1932`, where its gate `χ ≤ 16 ω` becomes tight. On this range
`L̄ = 3 a/8 + 101/1344`, and every gate is affine in `a`. The pair cap is the row 6 pair cap
under excess. -/

@[expose] public section

namespace Erdos361.Row6

/-- **Row 6 on `[37/336, 227/1932]`.** On multiples of `4620`, `P(37/84) ≤ 3/28`. -/
theorem profile_le_threeWindowsLow {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha : 37 / 336 ≤ a) (ha' : a ≤ 227 / 1932) : P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  have h420 : ∀ᶠ n in U, 420 ∣ n := hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  have hcap := leastWindowPairCap hP hclass hexcess (by linarith only [ha])
  have hL : threeWindowCap (37 / 84) a = 3 * a / 8 + 101 / 1344 := by
    rw [threeWindowCap, max_eq_right (by linarith only [ha'])]
    ring
  have h := profile_le_of_threeWindowsLow (s := 37 / 84) (B := 3 / 28) hP h420 hcap
    (by linarith only [ha]) (by linarith only [ha]) (by linarith only [ha'])
    (by linarith only [ha]) (by linarith only [ha]) (by linarith only [ha'])
    (by linarith only [ha']) (by rw [hL]; linarith only [ha'])
    (by rw [hL]; linarith only [ha']) (by rw [hL]; linarith only [ha, ha'])
  linarith only [h, hexcess]

end Erdos361.Row6
