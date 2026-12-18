module

public import Erdos361.Exact.TwoBandTerminal
import Erdos361.Exact.TwoBandSmallFirstCProjection
import Erdos361.Exact.TwoBandSmallFirstKneser
import Erdos361.Exact.TwoBandSmallFirstEight
import Erdos361.UpperBound.General.JoinStrips
import Mathlib.Tactic.Linarith

/-! # The first scales at the right endpoint for multiples of 4620 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The projected pair fills the zero class of order eight. The
resulting tail contradicts the terminal mass. -/
theorem two_band_small_first_c {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a B : ℝ} (D : TwoBandTerminal U S P a B)
    (hB : B = 921 / 3080) (ha : a = 0) : False := by
  have hd : ∀ᶠ n in U, 4620 ∣ n := by
    have h11 := (D.hB.resolve_left (fun h => by linarith only [h.1, hB])).2
    filter_upwards [D.hS, h11] with n hn h
    omega
  apply two_band_small_first_eight D hB (by linarith)
  filter_upwards [two_band_first_projection D hB ha hd, D.hS, hd, D.hP.omits]
    with n hp hs hdn hn
  obtain ⟨hy, hupper, T, R, htr, hlower⟩ := hp
  exact two_band_small_first_kneser hs.2 (leastPositive_mem_of_pos hs.2)
    hn hdn hy htr.le hupper hlower

end Erdos361.Reciprocal
