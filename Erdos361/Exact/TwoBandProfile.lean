module

public import Erdos361.Exact.TwoBandTerminal
import Erdos361.Exact.TwoBandTerminalBounds
import Erdos361.Exact.TwoBandDoubled
import Erdos361.Exact.TwoBandLarge
import Erdos361.Exact.TwoBandMid
import Erdos361.Exact.TwoBandQuarter
import Erdos361.Exact.TwoBandSmall
import Erdos361.UpperBound.Anchors.A15.DoubledGate
import Mathlib.Tactic.Linarith

/-! # Equality on the plateau above two sevenths -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The terminal alternatives persist at an earlier cutoff only when
the first band of order seven is full. -/
theorem two_band_profile {s B : ℝ} (hl : 2 / 7 < s) (hu : s ≤ B) : TwoBandProfile s B := by
  intro U S P a hP hS ha hB hm
  obtain ⟨D, hs⟩ := two_band_terminal hP hS ha hB hu hm
  refine ⟨hs, ?_⟩
  rcases le_or_gt a (27 / 1000) with h | hlo
  · obtain ⟨hL, μ, lam, hμ, hz⟩ := two_band_small D h
    obtain ⟨heq, hfull⟩ := D.zero hl hu hs hμ hz
    exact Or.inr (Or.inl ⟨heq.symm.trans hL, heq, hfull⟩)
  rcases le_or_gt a (151 / 2310) with h | hlarge
  · have hpair : WindowPairCapUpTo P a (921 / 3080) := by
      rcases D.later.eq_or_lt with heq | hex
      · have hp := two_band_doubled hP hS heq.symm hlo
        exact fun u v hu _ hv _ => hp u v hu hv
      · exact A15.doubledGate U S P a hP hS hex hlo.le
    exact (two_band_mid D hpair hlo h).elim
  have heq := D.exterior hlarge.le
  have hp := two_band_doubled hP hS heq hlo
  by_cases hq : 3 / 28 ≤ a ∧ a ≤ 9 / 65
  · exact Or.inl (two_band_quarter_full hP hS heq hp hq.1 hq.2)
  have hout : a < 3 / 28 ∨ 9 / 65 < a := by
    rcases lt_or_ge a (3 / 28) with h | h
    · exact Or.inl h
    exact Or.inr (lt_of_not_ge fun h' => hq ⟨h, h'⟩)
  obtain ⟨hfull, hstrict⟩ := two_band_large hP hS heq hp hlarge.le hout
  have hlate : 921 / 3080 ≤ s := le_of_not_gt fun h => (hstrict s h).not_ge hm
  have hmax : B ≤ 921 / 3080 := by
    rcases hB with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith only [h]
  exact Or.inr (Or.inr ⟨(hu.trans hmax).antisymm hlate, (hmax.trans hlate).antisymm hu, hfull⟩)

end Erdos361.Reciprocal
