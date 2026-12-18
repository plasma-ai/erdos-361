module

public import Erdos361.Exact.SevenEarlySat
public import Erdos361.UpperBound.Rows.Row16.G15ShiftedLabels
import Erdos361.UpperBound.Rows.T2.HalfPairLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive-mass labels below the order-seven cutoff

Only the zero label and labels of positive mass enter the width sum.
Their first positions give a forbidden sum with the saturated tail,
and doubling that tail leaves room for at most two early labels.
-/

@[expose] public section

open Filter
open scoped Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Reciprocal

open Row16

/-- Before each eligible cutoff the occupied labels form a subset
of the longer support and cannot complete the target with the tail. -/
theorem seven_early_rank_labels {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s ell : ℝ} {e : ℕ} {b : ZMod e} {A B : Finset (ZMod e)}
    (D : SevenEarlyData U S P a s) (H : SevenEarlySat D e b A B ell) (hH : 0 ≤ 1 - ell) :
    ∃ (V : Finset (ZMod e)) (z : ZMod e → ℝ),
      (∀ r ∈ V, a ≤ z r) ∧ (e : ℝ) * P s ≤ ∑ r ∈ V, max 0 (s - z r) ∧
      (V.filter fun r => z r < 2 * ell - 1).card ≤ 2 ∧
      ∀ (h : ℕ) (t : ℝ), 0 < h → a < t → (h : ℝ) * t ≤ ell →
        let E := V.filter fun r => z r < t
        E ⊆ B ∧ 0 ∈ E ∧ b ∉ sumFinset (Fin.cons (A + B) (fun _ : Fin h => E)) := by
  classical
  have he : 0 < e := lt_of_lt_of_le (by decide) H.he
  let _ : NeZero e := ⟨he.ne'⟩
  have hs : 0 ≤ s := by linarith only [D.hl]
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs e
  let V := Finset.univ.filter fun r : ZMod e => r = 0 ∨ 0 < μ r
  let z (r : ZMod e) := if r = 0 then a else lam r
  let E (t : ℝ) := V.filter fun r => z r < t
  have hz (r : ZMod e) (hr : r ∈ V) : a ≤ z r := by
    by_cases hr₀ : r = 0
    · simp [z, hr₀]
    · have hμ := (Finset.mem_filter.mp hr).2.resolve_left hr₀
      rw [show z r = lam r from ite_eq_right hr₀]
      exact (labelPacking he D.hP hs hL hμ).2
  have hE₀ {t : ℝ} (ht : a < t) : 0 ∈ E t := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, by simpa [z] using ht⟩
  have hcost {t : ℝ} (ht : a < t) (r : ZMod e) (hr : r ∈ E t) : ∃ c < t, LabelCost U S e r c := by
    obtain ⟨hrV, hrlt⟩ := Finset.mem_filter.mp hr
    by_cases hr₀ : r = 0
    · subst r
      exact ⟨0, D.ha.trans_lt ht, labelCost_zero e⟩
    · have hμ := (Finset.mem_filter.mp hrV).2.resolve_left hr₀
      exact ⟨lam r, by simpa only [z, ite_eq_right hr₀] using hrlt,
        labelCost_of_leastScale D.hP.le_atTop hL hμ⟩
  refine ⟨V, z, hz, ?_, ?_, ?_⟩
  · rw [← sum_labelMass D.hP.toIsProfile hL,
      ← Finset.sum_subset (Finset.subset_univ V) (fun r _ hr => ?_)]
    · apply Finset.sum_le_sum
      intro r hr
      by_cases h₀ : r = 0
      · subst r
        simpa only [z, ite_eq_left rfl] using labelMass_le_width he D.hP hs hL 0
      · have hμ := (Finset.mem_filter.mp hr).2.resolve_left h₀
        rw [show z r = lam r from ite_eq_right h₀]
        exact le_max_of_le_right (by linarith only [(labelPacking he D.hP hs hL hμ).1])
    · have hn : ¬ 0 < μ r := fun h => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)
      exact le_antisymm (le_of_not_gt hn) (labelMass_nonneg hL r)
  · by_cases ht : a < 2 * ell - 1
    · have hT₀ : 0 ∈ A + B + (A + B) := by
        simpa only [add_zero] using Finset.add_mem_add H.hzero H.hzero
      have hCC := T2.halfSupport_double_card H.hzero H.hcard H.hmiss
      have htail₂ (r : ZMod e) (hr : r ∈ A + B + (A + B)) : LabelTail U S e r (2 - 2 * ell) := by
        obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hr
        have h := T2.labelTail_add_labelTail D.hP.le_atTop hH hH (H.hT p hp) (H.hT q hq)
        simpa only [show (1 - ell) + (1 - ell) = 2 - 2 * ell by ring] using h
      obtain ⟨f, hf, hfe, hfk, _, hE⟩ := r40_rank_occupancy (h := 1) (k := 2) (H := 2 - 2 * ell) D.hP
        he Nat.one_pos (by linarith only [hH]) (by push_cast; linarith) H.hb hT₀ (hE₀ ht)
        hCC htail₂ (hcost ht)
      obtain ⟨v, hv⟩ := Odd.of_dvd_nat H.hodd hfe
      have hf₁ : f = 1 := by omega
      simpa only [hf₁, Nat.div_one, Nat.reduceSub, Nat.reduceAdd, Nat.one_mul] using hE
    · have hempty : E (2 * ell - 1) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun r hr =>
        (not_lt_of_ge ((le_of_not_gt ht).trans (hz r (Finset.mem_filter.mp hr).1)))
          (Finset.mem_filter.mp hr).2
      change (E _).card ≤ 2
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  · intro h t hh ht hbudget
    refine ⟨?_, hE₀ ht, ?_⟩
    · intro r hr
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2 with rfl | hμ
      · exact H.hB₀
      · exact H.hB μ lam hL r hμ
    · intro hhit
      obtain ⟨w, hw, hsum⟩ := (mem_sumFinset_iff _ _).mp hhit
      have hw₀ : w 0 ∈ A + B := hw 0
      have hwE (i : Fin h) : w i.succ ∈ E t := hw i.succ
      choose c hct hc using fun i => hcost ht (w i.succ) (hwE i)
      have hF := labelTail_add_labelCost hH (H.hT _ hw₀) (labelCost_sum hc)
      rw [Fin.sum_univ_succ] at hsum
      rw [hsum] at hF
      let i₀ : Fin h := ⟨0, hh⟩
      have hsum_lt : ∑ i : Fin h, c i < (h : ℝ) * t := by
        have hlt := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin h)))
          (fun i _ => (hct i).le) ⟨i₀, Finset.mem_univ _, hct i₀⟩
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hlt
      linarith only [one_le_of_labelTail_target D.hP H.hb hF, hsum_lt, hbudget]

end Erdos361.Reciprocal
