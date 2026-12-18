module

public import Erdos361.Exact.NinthsData
import Erdos361.Exact.NinthsClip
import Erdos361.Exact.NinthsEven
import Erdos361.Exact.NinthsFull
import Erdos361.Exact.NinthsLowLev
import Erdos361.Exact.NinthsThree
import Mathlib.Tactic.Linarith

/-! # The first band at four ninths for minima from two twenty-firsts to one ninth -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The three-window estimate supplies enough mass to force a full first band. -/
theorem ninths_low {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (D : NinthsData U S P a) (hc : NinthsCap U S P) (ha : 2 / 21 ≤ a) (hu : a < 1 / 9) :
    P (1 / 9) - P (1 / 10) = 1 / 90 := by
  have hp := ninths_three D hc ha hu
  obtain ⟨d, j, ρ, y, b, hd, hj, hab, hbc, hPb, hwLo, hwHi, hbLim, hwLim, hev, hfill⟩ :=
    T3.prefixLevBlock_mem D.hP (c := 4 / 9 - 3 * a) (by linarith) (by linarith)
  have L : NinthsLev U S P a b d j ρ y :=
    ⟨hd, hj, hab, hbc, hPb, hwLo, hwHi, hbLim, hwLim, hev, hfill⟩
  rcases ninths_low_lev D ha hu hp L with hf | ⟨hw, h10⟩ | ⟨rfl, he⟩
  · exact ninths_full D hc ha hu hf
  · exact (ninths_clip D hc ha hu hp L hw h10).elim
  · exact (ninths_even D hc ha hu hp L he).elim

end Erdos361.Reciprocal
