module

public import Erdos361.Exact.ElevenSideTransfer
import Erdos361.Exact.ElevenSideAnchor
import Erdos361.Exact.ElevenSideDoubled
import Erdos361.Exact.ElevenSideGrowth
import Erdos361.Exact.ElevenSideLeft
import Erdos361.Exact.ElevenSideLow
import Erdos361.Exact.ElevenSideShells
import Erdos361.Exact.ElevenSideTerminal
import Erdos361.Exact.ElevenSideWedges
import Erdos361.Exact.ElevenSideWindows
import Erdos361.Exact.ElevenSideZero

/-!
# Equality on either side of the three-tenths transition

The order-eleven profile has full mass in residue zero. The interval
above one quarter is the only additional possibility at 43/140.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem side_positive {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : ElevenSideData U S P a s) : False := by
  rcases le_total a (s / 11) with h | h
  · exact eleven_side_low D h
  rcases le_or_gt s (7 / 23) with hs | hs
  · rcases le_or_gt a (s / 10) with h₁ | h₁
    · exact eleven_side_ten D hs h h₁
    rcases le_total a (39 / 1000) with h₂ | h₂
    · exact eleven_side_wedges D hs h₁ h₂
    rcases le_total a ((6 * s - 1) / 15) with h₃ | h₃
    · exact eleven_side_shells D hs h₂ h₃
    rcases lt_or_ge a (min (8 / 125) (8 * Row21.bound s / 7)) with h₄ | h₄
    · exact eleven_side_growth_left D hs h₃ h₄
    · exact eleven_side_shifted D hs h₄
  · rcases le_total a ((6 * s - 1) / 15) with h₁ | h₁
    · exact eleven_side_windows D hs h h₁
    rcases le_total a (63 / 1000) with h₂ | h₂
    · exact eleven_side_growth_right D hs h₁ h₂
    · exact eleven_side_terminal D hs h₂ fun u v hu _ hv _ => eleven_side_doubled D h u v hu hv

theorem eleven_side_profile_left {s : ℝ} (hl : 83 / 280 < s) (hu : s < 3 / 10) :
    ElevenSideLeft s := by
  intro U S P a hP hS ha hm
  rcases ha.eq_or_lt with h | h
  · subst a
    exact eleven_side_zero_left hP hS hl hu hm
  · exact (eleven_side_left hP hS hl hu hm h).elim

theorem eleven_side_profile_right {s : ℝ} (hl : 3 / 10 < s) (hu : s ≤ 43 / 140) :
    ElevenSideRight s := by
  intro U S P a hP hS ha hm
  rcases ha.eq_or_lt with h | h
  · subst a
    exact Or.inr (eleven_side_zero_right hP hS hl hu hm)
  rcases le_total a (327 / 5000) with hb | hb
  · have hlow := eleven_side_anchor hP hS hl hu hm h
    have D : ElevenSideData U S P a s := ⟨hP, hS, hl, hu, h, hb, hm, hlow⟩
    exact (side_positive D).elim
  · exact Or.inl (eleven_side_high hP hS hl hu hm hb)

end Erdos361.Reciprocal
