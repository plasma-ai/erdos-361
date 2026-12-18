module

public import Erdos361.UpperBound.Rows.Row16.G15RankIntegral
public import Erdos361.Certificates.Row16R40Envelope.Sound
import Erdos361.UpperBound.Rows.T2.HalfPairLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Occupied widths at the true minimum for a shifted saturated half pair -/

@[expose] public section

open Filter Topology
open scoped BigOperators Pointwise

namespace Erdos361.Row16

open Certificates.Row16R40Envelope (occupancy term_le_occupancy)

/-- The shifted tail height leaves an early cap of two labels. All widths,
including the width of label zero, start no earlier than the actual minimum. -/
theorem g15_shifted_label_widths {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s ell : ℝ} {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n) (he : 0 < e)
    (hs : 0 ≤ s) (hH : 0 ≤ 1 - ell) (hD : a < 2 * ell - 1)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hC₀ : 0 ∈ C)
    (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (htail : ∀ c ∈ C, LabelTail U S e c (1 - ell)) :
    ∃ (V : Finset (ZMod e)) (z : ZMod e → ℝ),
      (∀ r ∈ V, a ≤ z r) ∧ (e : ℝ) * P s ≤ ∑ r ∈ V, max 0 (s - z r) ∧
      (V.filter fun r => z r < 2 * ell - 1).card ≤ 2 ∧
      ∀ (h : ℕ) (t : ℝ), 0 < h → (h : ℝ) * t ≤ ell →
        (V.filter fun r => z r < t).card ≤ occupancy e 60 ((e + 1) / 2) h := by
  classical
  let _ : NeZero e := ⟨he.ne'⟩
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale (fun _ => by positivity)
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs e
  let V := Finset.univ.filter fun r : ZMod e => r = 0 ∨ 0 < μ r
  let z (r : ZMod e) := if r = 0 then a else lam r
  let E (t : ℝ) := V.filter fun r => z r < t
  have hz (r : ZMod e) (hr : r ∈ V) : a ≤ z r := by
    by_cases hr₀ : r = 0
    · simp [z, hr₀]
    · have hμ := (Finset.mem_filter.mp hr).2.resolve_left hr₀
      rw [show z r = lam r from ite_eq_right hr₀]
      exact (labelPacking he hP hs hL hμ).2
  have hE₀ {t : ℝ} (ht : a < t) : 0 ∈ E t := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, by simpa [z] using ht⟩
  have hcost {t : ℝ} (ht : a < t) (r : ZMod e) (hr : r ∈ E t) : ∃ c < t, LabelCost U S e r c := by
    obtain ⟨hrV, hrlt⟩ := Finset.mem_filter.mp hr
    by_cases hr₀ : r = 0
    · subst r
      exact ⟨0, ha.trans_lt ht, labelCost_zero e⟩
    · have hμ := (Finset.mem_filter.mp hrV).2.resolve_left hr₀
      exact ⟨lam r, by simpa only [z, ite_eq_right hr₀] using hrlt,
        labelCost_of_leastScale hP.le_atTop hL hμ⟩
  refine ⟨V, z, hz, ?_, ?_, ?_⟩
  · rw [← sum_labelMass hP.toIsProfile hL,
      ← Finset.sum_subset (Finset.subset_univ V) (fun r _ hr => ?_)]
    · apply Finset.sum_le_sum
      intro r hr
      by_cases h₀ : r = 0
      · subst r
        simpa only [z, ite_eq_left rfl] using labelMass_le_width he hP hs hL 0
      · have hμ := (Finset.mem_filter.mp hr).2.resolve_left h₀
        rw [show z r = lam r from ite_eq_right h₀]
        exact le_max_of_le_right (by linarith only [(labelPacking he hP hs hL hμ).1])
    · have hn : ¬ 0 < μ r := fun h => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)
      exact le_antisymm (le_of_not_gt hn) (labelMass_nonneg hL r)
  · have hT₀ : 0 ∈ C + C := by simpa only [add_zero] using Finset.add_mem_add hC₀ hC₀
    have hCC := T2.halfSupport_double_card hC₀ hcard hmiss
    have htail₂ (r : ZMod e) (hr : r ∈ C + C) : LabelTail U S e r (2 - 2 * ell) := by
      obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hr
      have h := T2.labelTail_add_labelTail hP.le_atTop hH hH (htail p hp) (htail q hq)
      simpa only [show (1 - ell) + (1 - ell) = 2 - 2 * ell by ring] using h
    obtain ⟨f, hf, hfe, hfk, _, hE⟩ := r40_rank_occupancy (h := 1) (k := 2) (H := 2 - 2 * ell) hP
      he Nat.one_pos (by linarith only [hH]) (by push_cast; linarith) hb hT₀ (hE₀ hD) hCC htail₂ (hcost hD)
    have heodd : Odd e := ⟨C.card, by omega⟩
    obtain ⟨v, hv⟩ := Odd.of_dvd_nat heodd hfe
    have hf₁ : f = 1 := by omega
    simpa only [hf₁, Nat.div_one, Nat.reduceSub, Nat.reduceAdd, Nat.one_mul] using hE
  · intro h t hh hbudget
    by_cases ht : a < t
    · have hC : e - (e + 1) / 2 ≤ C.card := by omega
      obtain ⟨f, hf, hfe, hfk, hnot, hE⟩ := r40_rank_occupancy hP he hh hH
        (by linarith only [hbudget]) hb hC₀ (hE₀ ht) hC htail (hcost ht)
      have hno : ¬ e / f ∣ 60 := by
        intro hd
        obtain ⟨n, hn, hn'⟩ := (hnot.and h60).exists
        exact hn (hd.trans hn')
      exact hE.trans (term_le_occupancy hf hfe hfk hno)
    · have hempty : E t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun r hr =>
        (not_lt_of_ge ((le_of_not_gt ht).trans (hz r (Finset.mem_filter.mp hr).1)))
          (Finset.mem_filter.mp hr).2
      change (E t).card ≤ _
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _

end Erdos361.Row16
