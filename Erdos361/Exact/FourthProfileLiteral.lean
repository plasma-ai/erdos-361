module

public import Erdos361.Exact.FourthProfileLiteralCover
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeConductorsGlobal
public import Erdos361.UpperBound.Anchors.LiteralConductor
import all Erdos361.UpperBound.Anchors.LiteralConductor
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Rows.Row19.Strips
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Equality at the literal conductor ceilings -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open Anchors Certificates.LiteralConductor

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
  {P : ℝ → ℝ} {a : ℝ} {e : ℕ}

/-- A full label costs zero in the limit. Adding its representatives
to the given tail covers every multiple of nine at the same height. -/
private theorem literal_nine_tail [NeZero e] {f : ZMod e ≃+ ZMod e} {r : ZMod e}
    (hcost : LabelCost U S e (f r) 0)
    (hgen : ∀ x : ZMod e, ∃ j : ℕ, j • r = (9 : ℕ) • x)
    (htail : LabelTail U S e 0 (literalCeiling e)) :
    LabelTail U S 9 0 (7 / 30) := by
  have hall (x : ZMod e) : LabelTail U S e ((9 : ℕ) • x) (7 / 30) := by
    obtain ⟨j, hj⟩ := hgen (f.symm x)
    have h := congrArg f hj
    rw [map_nsmul, map_nsmul, AddEquiv.apply_symm_apply] at h
    have hjc := labelCost_sum (r := fun _ : Fin j => f r) (κ := fun _ => 0) (fun _ => hcost)
    have ht := labelTail_add_labelCost (literalCeiling_bounds e).1 htail hjc
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_zero,
      zero_add, add_zero, h] using Row19.labelTail_mono ht
        (by simpa using (literalCeiling_bounds e).2 : literalCeiling e + ∑ _ : Fin j, (0 : ℝ) ≤
          7 / 30)
  intro ε hε
  filter_upwards [eventually_all.2 (fun x => hall x ε hε)] with n hn z hz h
  obtain ⟨k, rfl⟩ := (ZMod.natCast_eq_zero_iff z 9).mp hz
  exact hn k _ (by simp [nsmul_eq_mul]) h

/-- The cover forces a saturated class and identifies the subgroup
it generates. This also rules out every positive minimum scale. -/
theorem fourth_literal_equality (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 ≤ a)
    (he : e ∈ Row25.literalOrders) (htail : LabelTail U S e 0 (literalCeiling e))
    (hm : 1 / 30 ≤ P (7 / 30)) : a = 0 ∧ LabelTail U S 9 0 (7 / 30) := by
  change e ∈ ({16, 18, 24, 25, 27} : Finset ℕ) at he
  classical
  have he0 : 0 < e := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> decide
  let _ : NeZero e := ⟨he0.ne'⟩
  have hs : (0 : ℝ) ≤ 7 / 30 := by norm_num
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
  have hzero := zeroLabelMass_le_of_lastOmission he0 hP.le_atTop hs hL hD hmiss
  rw [max_eq_left hDs] at hzero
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
  have hsite (r : ZMod e) : z r ≤ 7 / 30 := by
    have h := labelMass_le_width he0 hP hs hL (f r)
    exact h.trans (max_le hs (by linarith))
  have hcost (r : ZMod e) (hr : r ∈ insert 0 T) : LabelCost U S e (f r) (7 / 30) := by
    have hsmall : LabelCost U S e (f r) (7 / 30 - z r) ∨ r = 0 := by
      rcases Finset.mem_insert.mp hr with h | h
      · exact Or.inr h
      · exact Or.inl (labelCost_of_width he0 hP hs hL (hT h))
    rcases hsmall with ⟨m, hm, hc⟩ | rfl
    · exact ⟨m, hm, fun ε hε => (hc ε hε).mono fun n hn => hn.trans
        (mul_le_mul_of_nonneg_right (by linarith [hzNonneg r]) (Nat.cast_nonneg n))⟩
    · simpa only [map_zero] using (show LabelCost U S e 0 (7 / 30) from
        ⟨fun _ => 0, Eventually.of_forall fun n => ⟨(S n).zero_mem, by simp⟩,
          fun ε hε => Eventually.of_forall fun n => by
            simpa only [Nat.cast_zero] using mul_nonneg (by linarith : 0 ≤ 7 / 30 + ε)
              (Nat.cast_nonneg n)⟩)
  have htriple := literalTarget_not_mem_triple hP hb hD0 hDs htailD f hf hcost
  have hw : WidthsHold e d T z := by
    refine ⟨hzNonneg, hzAbsent, hsite, ?_, ?_⟩
    · intro h _ _ w hw hsum
      have hlabel : ∑ i, f (w i) = b := by rw [← map_sum, hsum, hf]
      have hrow := labelTailRow hP hL hs he0 hb (fun i => f (w i))
        (fun i => hT (hw i)) hD0 (by simpa only [hlabel, sub_self] using htailD)
      change (∑ i, z (w i)) ≤ _ at hrow
      rw [hz0]
      constructor
      · exact hrow.trans (by linarith [show D ≤ (literalCeilingQ e : ℝ) from hDC])
      · linarith
    · intro h hh _ w hw hsum _
      have hrow := labelMass_word_le_of_absent he0 hP hs hL (fun i => f (w i)) hh
        (fun i => hT (hw i)) (by rw [← map_sum]; exact hzAbsent _ hsum)
      exact hrow
  have hmass : ∑ r, z r = e * P (7 / 30) :=
    (f.toEquiv.sum_comp μ).trans (sum_labelMass hP.toIsProfile hL)
  have hlow : (e : ℝ) / 30 ≤ ∑ r, z r := by
    rw [hmass]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg e)
  obtain ⟨r, hr, hgen⟩ := literal_tight_width hd hT0 htriple hw (fun _ h => hT h) hlow
  change μ (f r) = 7 / 30 at hr
  have hwidth := labelMass_le_width he0 hP hs hL (f r)
  have hc := labelCost_of_width he0 hP hs hL (show 0 < μ (f r) by linarith)
  rw [hr, sub_self] at hc
  refine ⟨?_, literal_nine_tail hc hgen htail⟩
  rcases le_max_iff.mp hwidth with h | h <;> linarith

theorem fourth_thirteen_literal (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a)
    (he : e ∈ Row25.literalOrders) (ht : LabelTail U S e 0 (literalCeiling e)) :
    P (7 / 30) < 1 / 30 := by
  exact lt_of_not_ge fun hm => ha.ne' (fourth_literal_equality hP h420 ha.le he ht hm).1

end Erdos361.Reciprocal
