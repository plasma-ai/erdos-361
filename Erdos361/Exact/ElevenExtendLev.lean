module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Exact.ElevenExtendLevStrips
import Erdos361.Exact.ElevenExtendStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The exceptional scale in the five strips at eleven thirty-sixths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Only the prefix two periods below eleven thirty-sixths survives
the translated interval tests, and its entire width is occupied. -/
theorem eleven_extend_lev {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hm : P (11 / 36) = 1 / 18)
    (htail : P (11 / 36) - P (67 / 220) = 11 / 36 - 67 / 220)
    (ha : 327 / 5000 ≤ a) (hb : a < 5 / 36) :
    a = 1 / 10 ∧ P (19 / 180) = 1 / 180 := by
  have hlev {v : ℝ} (hv : 0 < P v) :=
    eleven_extend_lev_base hP hS (by norm_num) (by norm_num) (by norm_num) htail hv
  rcases eleven_extend_strips hP hS hm htail ha hb with
    ⟨hu, hp⟩ | ⟨hl, hu, hp⟩ | ⟨hl, hu, hp⟩ | ⟨hl, hu, hp⟩ | ⟨hl, hp⟩
  · exact (eleven_extend_lev_first ha hu hp (hlev (by linarith))).elim
  · have h := eleven_extend_lev_two hl (by linarith) (.inl ⟨rfl, hu⟩) hp (hlev (by linarith))
    linarith
  · obtain ⟨-, he, hp'⟩ :=
      eleven_extend_lev_two (by linarith) hu (.inr rfl) hp (hlev (by linarith))
    rw [show (11 : ℝ) / 36 - 2 * a = 19 / 180 by linarith] at hp'
    exact ⟨he, hp'⟩
  · exact (eleven_extend_lev_one hl hb (.inl ⟨rfl, hu⟩) hp (hlev (by linarith))).elim
  · exact (eleven_extend_lev_one (by linarith) hb (.inr ⟨rfl, hl⟩) hp (hlev (by linarith))).elim

end Erdos361.Reciprocal
