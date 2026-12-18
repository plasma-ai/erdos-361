module

public import Erdos361.Exact.TwoBandTerminal
import Erdos361.Exact.TwoBandSmallFirstL
import Erdos361.Exact.TwoBandSmallFirstC
import Erdos361.Exact.TwoBandSmallSparse
import Erdos361.Exact.TwoBandSmallWindows
import Erdos361.Exact.TwoBandSmallJoint
import Erdos361.Exact.TwoBandSmallFixed
import Erdos361.Exact.TwoBandSmallCount
import Erdos361.Exact.TwoBandSmallSite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Small minima on the two plateaus above two sevenths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a B : ℝ}

/-- Pairing the windows in reverse suffices on the last range of small
minima. At the later endpoint the stronger fixed rate is needed. -/
private theorem two_band_small_upper (D : TwoBandTerminal U S P a B)
    (hl : 414127999 / 32541250000 ≤ a) (hu : a ≤ 27 / 1000) : False := by
  have h : a ≤ 1223 / 29260 := by linarith only [hu]
  apply two_band_small_site D hl hu
  rcases D.hB with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · rw [ite_eq_left rfl]
    intro u v hu hv hu' hv' hb
    exact two_band_small_joint D hl h u v hu hv (by linarith only [hu']) (by linarith only [hv']) hb
  · rw [ite_eq_right (by norm_num : (921 : ℝ) / 3080 ≠ 83 / 280)]
    exact two_band_small_fixed D hl h

/-- Every positive minimum below the mesh endpoint is excluded by
one of the two finite pair bounds. -/
private theorem two_band_small_lower (D : TwoBandTerminal U S P a B)
    (ha : 0 < a) (hu : a ≤ Row20.shortStart) : False := by
  have hs := two_band_small_sparse D ha (hu.trans (by norm_num [Row20.shortStart]))
  rcases le_total a (1 / 135) with h | h
  · apply two_band_tiny D h hs
    intro η hη
    filter_upwards [two_band_tiny_windows D ha h] with n hn u v hu hv hb
    exact (hn u v hu hv hb).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hη.le) (Nat.cast_nonneg _))
  · exact two_band_small_mesh D h hu hs (two_band_small_windows D ha h hu)

/-- A small limiting minimum forces the first cutoff and a full zero
class modulo eleven through three tenths. -/
theorem two_band_small (D : TwoBandTerminal U S P a B) (hu : a ≤ 27 / 1000) :
    B = 83 / 280 ∧ ∃ μ lam : ZMod 11 → ℝ, LabelProfile U S (3 / 10) 11 μ lam ∧
      μ 0 = 3 / 10 := by
  rcases D.ha.eq_or_lt with h | h
  · rcases D.hB with ⟨hB, _⟩ | ⟨hB, _⟩
    · exact ⟨hB, two_band_small_first_l D hB (by linarith only [h])⟩
    · exact (two_band_small_first_c D hB h.symm).elim
  rcases le_total a Row20.shortStart with hl | hl
  · exact (two_band_small_lower D h hl).elim
  · exact (two_band_small_upper D hl hu).elim

end Erdos361.Reciprocal
