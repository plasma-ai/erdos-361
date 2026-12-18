module

public import Erdos361.Exact.SevenEarlySat
import Erdos361.Exact.SevenEarlyChoice
import Erdos361.Exact.SevenEarlyLarge
import Erdos361.Exact.SevenEarlyLev
import Erdos361.Exact.SevenEarlyPair
import Erdos361.Exact.SevenEarlySmall
import Erdos361.Exact.SevenEarlyTestsProof
import Erdos361.Exact.SevenEarlyWindows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Reduction to the larger odd quotients on the order-seven ramp

At the unique boundary point for the minimum, a pair of copies of
the last window reaches the full rate. Otherwise use the chosen
periods or take two copies of the minimum.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- At the exceptional point the prefix below the final window ends
at one sixth, where the earlier ramp supplies the required bound. -/
private theorem seven_early_boundary (D : SevenEarlyData U S P a s)
    (hs : s = 5 / 18) (ha : a = 1 / 9) : False := by
  have hy := leastPositive_actualPeriod D.hP (by linarith)
  have hp : P (s - a) ≤ (2 * (s - a) - 1 / 6) / 7 :=
    seven_early_overlap D (by linarith) (by linarith)
  have hfull : 4 / 7 * a ≤ windowMass P a s + windowMass P a s := by
    unfold windowMass
    linarith [D.hm]
  obtain ⟨e, b, A, B, H, hcap⟩ := seven_early_pair D (ell := 2 / 5) hy
    (by linarith) (le_refl s) (by linarith) (by linarith) (by linarith)
  have he := H.he
  have he' : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
  have hratio := le_of_mul_le_mul_right (hfull.trans hcap) hy.pos
  have hbound := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * e)).mp hratio
  have he₇ : e ≤ 7 := by exact_mod_cast (show (e : ℝ) ≤ 7 by linarith)
  exact seven_early_small D H (Or.inl (by omega)) le_rfl

private theorem seven_early_support (D : SevenEarlyData U S P a s) (hb : a ≤ 1 / 7) :
    (27 / 100 ≤ s ∨ 1 / 25 ≤ a) ∧
      ∃ e b A B, SevenEarlySat D e b A B
        (2 * s - max 0 (min (3 * a / 4) (4 * s - 1 - 5 * a / 2))) := by
  rcases le_or_gt a (101 / 1000) with ha | ha
  · obtain ⟨x, y, u, v, hx, hy, hau, huv, hs, hb', h⟩ := seven_early_periods D ha
    rcases h with ⟨hl, hu⟩ | ⟨ht, hsa, htest⟩
    · have hp := seven_early_overlap D hl hu
      rw [← sub_sub] at hp
      obtain ⟨e, b, A, B, H, he⟩ := seven_early_windows_full D hx hy huv hs hb'
        (by linarith only [hp])
      exact (seven_early_small D H (Or.inl he) (by linarith [D.hu])).elim
    · have hp := seven_early_tests D (sub_nonneg.mpr hs) htest
      rw [← sub_sub] at hp
      obtain ⟨e, b, A, B, H, -⟩ := seven_early_windows D hx hy huv hs hb' hau ht
        (Or.inl rfl) hp
      exact ⟨hsa, e, b, A, B, H⟩
  rcases seven_early_lev_exception D (by linarith) hb with h | ⟨hs, ha'⟩
  · have hy := leastPositive_actualPeriod D.hP (by linarith)
    have hzero := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (s - a - a)
      (by linarith [D.hu])
    obtain ⟨e, b, A, B, H, -⟩ := seven_early_windows D hy hy le_rfl
      (by linarith [D.hl, seven_early_lev_bound D hb]) (by linarith [D.hu]) le_rfl
      (by linarith [D.hu]) (Or.inr rfl) (by linarith)
    exact ⟨Or.inr (by linarith), e, b, A, B, H⟩
  · exact (seven_early_boundary D hs ha').elim

/-- Every remaining quotient has order at least eleven and the
common tail height needed by the rank comparisons. -/
theorem seven_early_reduction (D : SevenEarlyData U S P a s) :
    a ≤ 7 / 60 ∧ (27 / 100 ≤ s ∨ 1 / 25 ≤ a) ∧
      ∃ e b A B, 11 ≤ e ∧ SevenEarlySat D e b A B
        (2 * s - max 0 (min (3 * a / 4) (4 * s - 1 - 5 * a / 2))) := by
  have hb : a ≤ 1 / 7 := le_of_not_gt fun h => seven_early_large D h.le
  have ha := seven_early_lev_bound D hb
  obtain ⟨hsa, e, b, A, B, H⟩ := seven_early_support D hb
  refine ⟨ha, hsa, e, b, A, B, ?_, H⟩
  by_contra! h
  have he := H.he
  have hodd := Nat.odd_iff.mp H.hodd
  have hmax : max 0 (min (3 * a / 4) (4 * s - 1 - 5 * a / 2)) ≤ 7 / 80 :=
    max_le (by norm_num) ((min_le_left _ _).trans (by linarith))
  exact seven_early_small D H (by omega) (by linarith [D.hl])

end Erdos361.Reciprocal
