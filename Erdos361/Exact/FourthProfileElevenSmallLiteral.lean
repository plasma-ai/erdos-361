module

public import Erdos361.UpperBound.Anchors.LiteralConductorChecked
import Erdos361.Exact.ElevenExtendRetained
import all Erdos361.UpperBound.Anchors.LiteralConductor
import Erdos361.Certificates.LiteralConductor.Cover
import Erdos361.UpperBound.Rows.Row19.Strips
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Strict literal conductor comparisons on the order-eleven ramp below one quarter

At two ninths there is room to increase the zero-label width in the
finite comparison at seven thirtieths. At the other endpoint equality
would require a full terminal interval, contradicting the tail.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open Anchors Certificates.LiteralConductor

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ} {e : ℕ}

/-- The extra width at zero is half the difference between the two cutoffs. -/
private theorem literal_left_strict (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (he : e ∈ ({16, 18, 24, 25, 27} : Finset ℕ))
    (he0 : 0 < e) (htail : LabelTail U S e 0 (literalCeiling e)) :
    P (2 / 9) < 1 / 30 := by
  classical
  let _ : NeZero e := ⟨he0.ne'⟩
  have hs : (0 : ℝ) ≤ 2 / 9 := by norm_num
  obtain ⟨hC0, hCs⟩ := literalCeiling_bounds e
  obtain ⟨b, hb⟩ := eventually_targetLabel U e
  have hb0 : b ≠ 0 := by
    intro h
    subst b
    linarith [one_le_of_labelTail_target hP hb htail]
  obtain ⟨d, hd, f, hf⟩ := literalTarget_normalize he hb0 hb h420
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs e
  obtain ⟨K, D, hD0, hDC, hD, hmiss, htailD⟩ :=
    exists_lastOmittedMultiple U he0 hP.le_atTop hC0 htail
  have hDs := hDC.trans hCs
  have hzero := (zeroLabelMass_le_of_lastOmission he0 hP.le_atTop hs hL hD hmiss).trans
    (max_le (by norm_num) hDs)
  let z (r : ZMod e) := μ (f r)
  let T := Finset.univ.filter (fun r : ZMod e => r ≠ 0 ∧ 0 < z r)
  have hT {r : ZMod e} (hr : r ∈ T) : 0 < μ (f r) := (Finset.mem_filter.mp hr).2.2
  have hT0 : 0 ∉ T := by simp [T]
  have hz0 : z 0 = μ 0 := by simp [z]
  have hzNonneg (r : ZMod e) : 0 ≤ z r := labelMass_nonneg hL (f r)
  have hzAbsent (r : ZMod e) (hr : r ∉ insert 0 T) : z r = 0 := by
    have hr0 : r ≠ 0 := fun h => hr (h ▸ Finset.mem_insert_self _ _)
    exact le_antisymm (le_of_not_gt fun h => hr (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0, h⟩))) (hzNonneg r)
  have hcost (r : ZMod e) (hr : r ∈ insert 0 T) : LabelCost U S e (f r) (7 / 30) := by
    rcases Finset.mem_insert.mp hr with rfl | hr
    · rw [map_zero]
      exact ⟨fun _ => 0, Eventually.of_forall fun n => ⟨(S n).zero_mem, by simp⟩,
        fun ε hε => Eventually.of_forall fun n => by
          simpa only [Nat.cast_zero] using mul_nonneg (by linarith : 0 ≤ 7 / 30 + ε)
            (Nat.cast_nonneg n)⟩
    · obtain ⟨m, hm, hc⟩ := labelCost_of_width he0 hP hs hL (hT hr)
      exact ⟨m, hm, fun ε hε => (hc ε hε).mono fun n hn => hn.trans
        (mul_le_mul_of_nonneg_right (by linarith [hT hr]) (Nat.cast_nonneg n))⟩
  have htriple := literalTarget_not_mem_triple hP hb hD0 hDs htailD f hf hcost
  let v (r : ZMod e) := z r + if r = 0 then 1 / 180 else 0
  have hv (r : ZMod e) : z r ≤ v r := by unfold v; split <;> linarith
  have hvword {h : ℕ} {w : Fin h → ZMod e} (hw : ∀ i, w i ∈ T) :
      ∑ i, v (w i) = ∑ i, μ (f (w i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [v, z, (Finset.mem_filter.mp (hw i)).2.1]
  have hvrows : WidthsHold e d T v := by
    refine ⟨fun r => (hzNonneg r).trans (hv r), ?_, ?_, ?_, ?_⟩
    · intro r hr
      have hr0 : r ≠ 0 := fun h => hr (h ▸ Finset.mem_insert_self _ _)
      simp [v, hzAbsent r hr, hr0]
    · intro r
      have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
      have hsite : z r ≤ 2 / 9 := (labelMass_le_width he0 hP hs hL (f r)).trans
        (max_le hs (by linarith))
      unfold v
      split <;> linarith
    · intro h hh _ w hw hsum
      have hlabel : ∑ i, f (w i) = b := by rw [← map_sum, hsum, hf]
      have hrow := labelTailRow hP hL hs he0 hb (fun i => f (w i))
        (fun i => hT (hw i)) hD0 (by simpa only [hlabel, sub_self] using htailD)
      have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
      have hv0 : v 0 = μ 0 + 1 / 180 := by simp [v, hz0]
      rw [hvword hw, hv0]
      constructor
      · linarith only [hrow, hh', show D ≤ (literalCeilingQ e : ℝ) from hDC]
      · linarith only [hrow, hh', hzero]
    · intro h hh _ w hw hsum _
      have hrow := labelMass_word_le_of_absent he0 hP hs hL (fun i => f (w i)) hh
        (fun i => hT (hw i)) (by rw [← map_sum]; exact hzAbsent _ hsum)
      have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
      rw [hvword hw]
      linarith only [hrow, hh']
  have hcompare := literalConductorFinite e d hd T hT0 htriple v hvrows
  have hinc : ∑ r, z r < ∑ r, v r := Finset.sum_lt_sum (fun r _ => hv r)
    ⟨0, Finset.mem_univ _, by simp [v]⟩
  have hmass : ∑ r, z r = e * P (2 / 9) :=
    (f.toEquiv.sum_comp μ).trans (sum_labelMass hP.toIsProfile hL)
  rw [hmass] at hinc
  exact lt_of_mul_lt_mul_left (by simpa only [mul_one_div] using hinc.trans_le hcompare)
    (Nat.cast_nonneg e)

/-- A zero tail at the literal ceiling forces a strict shortfall throughout
the closed interval, including both points where the two lines meet the ramp. -/
theorem fourth_eleven_literal_all (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80)
    (he : e ∈ ({16, 18, 24, 25, 27} : Finset ℕ))
    (htail : LabelTail U S e 0 (literalCeiling e)) : P s < (3 * s - 3 / 10) / 11 := by
  have he0 : 0 < e := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> decide
  rcases eq_or_lt_of_le hs with rfl | hl
  · linarith only [literal_left_strict hP h420 he he0 htail]
  have hcap := literalConductor_of_labelTail hP h420 he htail
  rcases le_or_gt s (7 / 30) with h | h
  · linarith [Shared.profile_monotone hP.toIsProfile h]
  by_contra! hm
  have : NeZero e := ⟨he0.ne'⟩
  have hfull : P s - P (7 / 30) = s - 7 / 30 := by
    linarith [Shared.profile_sub_le hP.toIsProfile h.le]
  exact eleven_extend_tail hP (by norm_num) h (by linarith) hfull
    (Row19.labelTail_mono htail (by linarith [(literalCeiling_bounds e).2]))

/-- In the paired-window cases the common ceiling is seven thirtieths. -/
theorem fourth_eleven_literal (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80)
    (he : e ∈ ({18, 25, 27} : Finset ℕ))
    (htail : LabelTail U S e 0 (7 / 30)) : P s < (3 * s - 3 / 10) / 11 := by
  have he' : e ∈ ({16, 18, 24, 25, 27} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
    rcases he with rfl | rfl | rfl <;> decide
  have hceil : literalCeiling e = 7 / 30 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> norm_num [literalCeiling, literalCeilingQ]
  exact fourth_eleven_literal_all hP h420 hs hs' he' (by rwa [hceil])

end Erdos361.Reciprocal
