module

public import Erdos361.Exact.EighthJoinData
public import Erdos361.UpperBound.Rows.T7.LevPrefix
import Mathlib.Tactic.NormNum

/-! # The Lev prefix at the right endpoint of the plateau -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Outside the modular alternative, the three excluded tails and
divisibility by eleven give the same prefix bound at equality. -/
theorem eighth_join_lev {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : EighthJoinData U S P a) (hf : EighthJoinFree U S)
    {t : ℝ} (ht : 0 < t) : P t ≤ T7.levPrefix (7 / 20) (7 / 20) (2 / 15) t := by
  have h420 := D.hS.mono fun _ hn => (by decide : 420 ∣ 4620).trans hn.1
  have h₁₁ : ¬ LabelTail U S 11 0 (7 / 30) := by
    intro htail
    have hb : ∀ᶠ n : ℕ in U, (n : ZMod 11) = 0 := D.hS.mono fun n hn =>
      (ZMod.natCast_eq_zero_iff n 11).mpr ((by decide : 11 ∣ 4620).trans hn.1)
    have h := one_le_of_labelTail_target D.hP hb htail
    norm_num at h
  exact T7.levPrefix_le D.hP h420 ht (by norm_num) (by norm_num) (by norm_num)
    hf.1 hf.2.1 h₁₁ hf.2.2

end Erdos361.Reciprocal
