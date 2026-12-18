module

public import Erdos361.Exact.NinthsData
import Mathlib.Algebra.Ring.Parity

/-! # The half-period pair bound at four ninths -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

/-- Pair excess fills the saturated labels by four ninths. The odd quotient
classification then forces the order-eleven profile. -/
theorem ninths_pair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : NinthsData U S P a)
    (ho : NinthsOdd U S a)
    (h : ¬ (a = 0 ∧ (∀ᶠ n in U, ¬ 11 ∣ n) ∧
      ∃ μ lam : ZMod 11 → ℝ, LabelProfile U S (4 / 9) 11 μ lam ∧ μ 0 = 4 / 9)) :
    NinthsCap U S P := by
  intro y b hy u v hu hv hbudget hcut
  have heven : ∀ᶠ n : ℕ in U, Even n := D.hS.mono fun _ hn =>
    even_iff_two_dvd.mpr ((by decide : 2 ∣ 210).trans hn.1)
  have hpair {x z : ℝ} (hx : 0 ≤ x) (hxz : x ≤ z) (hbudget : 2 * (x + z) ≤ 1 + b)
      (hcut : x + z - 3 * b / 2 ≤ 4 / 9) :
      windowMass P b x + windowMass P b z ≤ b / 2 := by
    refine le_of_not_gt fun hexcess => ?_
    obtain ⟨e, r, A, B, _, _, θ, _, _, hodd, _, _, hzero, hsub, hmiss, _, hcard,
      _, _, hθ, htail⟩ := saturatedWindowPair_profile D.hP heven hy hx hxz hbudget
        (add_sub_cancel _ _).symm (sub_pos.mpr hexcess)
    have hzero' : (0 : ZMod e) ∈ A + B := by
      simpa only [add_zero] using Finset.add_mem_add hzero (hsub hzero)
    refine h (ho hodd hzero' hcard hmiss (htail.mono fun _ hn => hn.1) ?_)
    intro c hc
    apply labelTail_of_error D.hP.le_atTop hθ
    filter_upwards [htail] with n hn
    intro w hw hbound
    exact hn.2.2 w (hw.symm ▸ hc)
      ((add_le_add_left (mul_le_mul_of_nonneg_right hcut (Nat.cast_nonneg n)) _).trans hbound.le)
  rcases le_total u v with h | h
  · exact hpair hu h hbudget hcut
  · rw [add_comm u v] at hbudget hcut
    rw [add_comm]
    exact hpair hv h hbudget hcut

end Erdos361.Reciprocal
