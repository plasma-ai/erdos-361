module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.General.DefectivePureTriple
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.Rows.Row6.PairCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 6 on `[16/147, 37/336)` by the quarter bridge

The quarter bridge QB* at `s = 37/84`. The pair cap bounds `z₁ + z₂` (budget `4 s - 1 ≤ 7 a`),
the defective pure triple bounds `z₁` by `a/3 + (24 s - 6 - 41 a)/168`, and the repeated-slot
triple bounds `U₂`. Both cases close with the saturated margin at least `9/3136` and the site
bound at least `2/1029`. The right end `a = s/4` needs `4 a < s`, so it is left to the next
range. -/

@[expose] public section

namespace Erdos361.Row6

/-- **Row 6 on `[16/147, 37/336)`.** On multiples of `4620`, `P(37/84) ≤ 3/28`. -/
theorem profile_le_quarterBridge {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha : 16 / 147 ≤ a) (ha' : a < 37 / 336) : P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  have h420 : ∀ᶠ n in U, 420 ∣ n := hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  have hcap := leastWindowPairCap hP hclass hexcess (by linarith only [ha])
  have hz₁ := leastWindow_one_le_of_defectivePureTriple (s := 37 / 84) hP h420
    (by linarith only [ha]) (by linarith only [ha']) (by linarith only [ha])
  have hD : max 0 (a - 6 * (1 - 4 * (37 / 84) + 7 * a)) = 32 / 7 - 41 * a := by
    rw [max_eq_right (by linarith only [ha'])]
    ring
  have hW : max 0 (4 * (37 / 84) - 1 - 6 * a) = 16 / 21 - 6 * a := by
    rw [max_eq_right (by linarith only [ha'])]
    ring
  have h := profile_le_of_quarterBridge (s := 37 / 84) (B := 3 / 28) hP h420 hcap
    (by linarith only [ha]) (by linarith only [ha]) (by linarith only [ha'])
    (by linarith only [ha]) (by linarith only [ha]) (by linarith only [ha]) hz₁
    (by rw [hD, hW]; linarith only [ha, ha']) (Or.inl (by rw [hD]; linarith only [ha, ha']))
  linarith only [h, hexcess]

end Erdos361.Row6
