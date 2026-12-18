module

public import Erdos361.Exact.TenSideSmallData
import Erdos361.Exact.TenSideSmallDoubled
import Erdos361.Exact.TenSideSmallLeftRect
import Erdos361.Exact.TenSideSmallLowRect
import Erdos361.Exact.TenSideSmallRightRect
import Erdos361.Exact.TenSideSmallShift
import Erdos361.Exact.TenSideSmallTop
import Erdos361.Exact.TenSideSmallTripled
import Erdos361.Exact.TenSideSmallZero
import Erdos361.UpperBound.Rows.Row26.ShiftedPeak
import Mathlib.Tactic.Linarith

/-! # Small minimum scales on the order-thirteen ramp -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Below the shifted range the reverse pairing is already within
budget. The strict saving is needed at the left endpoint. -/
private theorem ten_side_low (D : TenSideSmallData U S P a s)
    (ha : 0 < a) (hb : a ≤ 133 / 5720) : False := by
  rcases le_total a ((1 - 3 * s) / 5) with h | h
  · let K := ⌊s / a⌋₊
    have hK : 1 ≤ K := Nat.le_floor (by rw [le_div_iff₀ ha]; push_cast; linarith [D.hl])
    have hKs : (K : ℝ) * a ≤ s := (le_div_iff₀ ha).mp
      (Nat.floor_le (div_nonneg (by linarith [D.hl]) ha.le))
    have hsK : s < ((K : ℝ) + 1) * a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
    have hp := ten_side_reverse D hK le_rfl (by linarith) hsK.le
      (fun _ _ hu hus hv hvs he =>
        ten_side_tripled_small D ha h hu hus hv hvs (by linarith) (by linarith))
    linarith only [D.hl, D.hm, hp, hKs]
  · have hhi : a ≤ 7 / 250 := by linarith
    have hp := ten_side_low_shift D ha hhi
      (fun _ _ => ten_side_tripled_shifted D h hhi)
    exact (hp.trans_le (Row26.shifted_peak D.hl D.hu.le ha hb)).not_ge D.hm.ge

private theorem ten_side_small_positive (D : TenSideSmallData U S P a s)
    (ha : 0 < a) (hb : a ≤ 1 / 25) : False := by
  rcases le_total a (133 / 5720) with h | h
  · exact ten_side_low D ha h
  have hp := ten_side_doubled D h
  rcases le_total a (7 / 250) with h' | h'
  · exact ten_side_low_rect D h h' hp
      (fun _ _ => ten_side_tripled_shifted D (by linarith [D.hl]) h')
  rcases le_or_gt s (7 / 23) with hs | hs
  · rcases le_total a (39 / 1000) with h₀ | h₀
    · exact ten_side_left_rect D hs h' h₀ hp
    · exact ten_side_top D hs h₀ hb hp
  · exact ten_side_right_rect D hs h' hb hp

/-- Through scale one twenty-fifth equality forces the zero label of
order thirteen to fill the prefix. -/
theorem ten_side_small (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 133 / 440 ≤ s) (hu : s < 11 / 36) (ha : 0 ≤ a) (hb : a ≤ 1 / 25)
    (hm : P s = (4 * s - 1 / 2) / 13) :
    ∃ μ lam : ZMod 13 → ℝ, LabelProfile U S s 13 μ lam ∧ μ 0 = s := by
  have D : TenSideSmallData U S P a s := ⟨hP, hS, hl, hu, ha, hm⟩
  rcases ha.eq_or_lt with h | h
  · subst a
    exact ten_side_zero D
  · exact (ten_side_small_positive D h hb).elim

end Erdos361.Reciprocal
