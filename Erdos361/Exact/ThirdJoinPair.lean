module

public import Erdos361.Exact.ThirdJoinData
import Erdos361.Exact.ThirdJoinBig
import Erdos361.Exact.ThirdJoinPairSmall
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Erdos361.UpperBound.General.SaturatedPair

/-! # The interleaved pair bound up to nineteen sixtieths -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

/-- An excessive pair would fill a saturated family of labels above
the common threshold, excluded at every odd quotient order. -/
theorem seven_late_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : SevenLateData U S P a s) : SevenLateCap U S P a s := by
  intro y Y u hy hu hus hbudget hheight
  refine le_of_not_gt fun hexcess => ?_
  have heven : ∀ᶠ n : ℕ in U, Even n := D.hS.mono fun _ hn =>
    even_iff_two_dvd.mpr ((by decide : 2 ∣ 60).trans hn.1)
  obtain ⟨e, b, A, B, _, _, θ, _, he, ho, _, hb, hA₀, hAB, hmiss, _, hcard, _, _, hθ, htail⟩ :=
    saturatedWindowPair_profile D.hP heven hy hu hus hbudget
      (add_sub_cancel _ _).symm (sub_pos.mpr hexcess)
  have hen : ¬ e ∣ 60 := by
    intro hd
    obtain ⟨n, hn, _, hs, _⟩ := (D.hS.and htail).exists
    exact hs.targetNotDvd (hd.trans hn.1)
  have hc : (0 : ZMod e) ∈ A + B := by
    simpa only [add_zero] using Finset.add_mem_add hA₀ (hAB hA₀)
  have htgt := htail.mono fun _ hn => hn.1
  have htails (c : ZMod e) (hc : c ∈ A + B) : LabelTail U S e c (sevenLateHeight a s) := by
    apply labelTail_of_error D.hP.le_atTop hθ
    filter_upwards [htail] with n hn
    intro z hz hZ
    exact hn.2.2 z (hz.symm ▸ hc)
      ((add_le_add_left (mul_le_mul_of_nonneg_right hheight (Nat.cast_nonneg n)) _).trans hZ.le)
  by_cases hlarge : 11 ≤ e
  · exact third_join_big D hlarge ho hen hc hcard hmiss htgt htails
  have hsmall : e = 7 ∨ e = 9 := by
    have := A10.seven_le_of_not_dvd_sixty he hen
    obtain ⟨k, hk⟩ := ho
    omega
  exact third_join_pair_small D hsmall hb hc hcard hmiss htgt htails

end Erdos361.Reciprocal
