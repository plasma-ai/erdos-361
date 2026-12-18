module

public import Erdos361.Exact.EighthJoinCeilingsPrime
import Erdos361.Exact.EighthRampEightNine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Zero-class ceilings at the switch at 23/60 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The tails at orders eight and nine are impossible. The tail at
order thirteen forces the modular alternative. -/
theorem eighth_join_ceilings {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : EighthJoinData U S P a) :
    EighthJoinThirteen U S ∨ EighthJoinFree U S := by
  by_cases ht : LabelTail U S 13 0 (2 / 15)
  · exact Or.inl (eighth_join_thirteen D ht)
  have h420 := D.hS.mono fun _ hn => (by decide : 420 ∣ 4620).trans hn.1
  have hfree {e : ℕ} (he : e = 8 ∨ e = 9) : ¬ LabelTail U S e 0 (7 / 20) := by
    intro htail
    have h := eighth_ramp_eight_nine_bound (s := 23 / 60) D.hP h420 D.ha (by norm_num)
      (by norm_num) (by linarith [D.hm]) he htail
    rw [D.hm] at h
    linarith
  exact Or.inr ⟨hfree (Or.inl rfl), hfree (Or.inr rfl), ht⟩

end Erdos361.Reciprocal
