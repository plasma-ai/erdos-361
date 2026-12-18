module

public import Erdos361.Exact.TenSideMidData
import all Erdos361.UpperBound.Rows.Row26.G27ShortPowers
import Erdos361.UpperBound.Rows.T5b.MixedSix
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The mixed sixfold bound at the order-ten and order-thirteen tie -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates

/-- The tighter width total from the next interval is less than the
mass at the tie, so the mixed bound also holds at equality. -/
theorem ten_side_mid_mixed {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : TenSideMidRamp U S P a s) (hs : s ≤ 7 / 23)
    (ha : 33 / 800 ≤ a) {t u : ℝ} (hu : 0 ≤ u) (hut : u ≤ t)
    (ht : t ≤ 7 / 23 - 3 * (33 / 800)) (hbudget : 4 * t + 2 * u ≤ 1 + a) :
    2 * windowMass P a t + windowMass P a u ≤ 14 / 25 * a := by
  have h420 : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n) :=
    D.hS.mono fun _ hn => ⟨(by decide : 420 ∣ 4620).trans hn.1, hn.2⟩
  have hbench : 27 / 500 < P (7 / 23) := by
    linarith [D.hm, D.hl, Shared.profile_monotone D.hP.toIsProfile hs]
  refine T5b.mixedSixGate_of_widths G27.shortMixed_ok D.hP h420 ha ?_ hu hut ht hbudget
  intro e he
  have he' : (0 : ℝ) < e := Nat.cast_pos.mpr he
  norm_num [G27.shortMixedTotal, NQ.val_ofFrac, Nat.cast_mul]
  linarith only [mul_lt_mul_of_pos_left hbench he']

end Erdos361.Reciprocal
