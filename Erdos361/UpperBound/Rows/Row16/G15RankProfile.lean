module

public import Erdos361.UpperBound.Rows.Row16.G15RankIntegral
public import Erdos361.Certificates.Row16R40Envelope.Sound
import Erdos361.UpperBound.Rows.T2.HalfPairLabels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Packing the eligible labels from a saturated G15 half pair -/

@[expose] public section

open Filter
open scoped BigOperators Pointwise

namespace Erdos361.Row16

open Certificates.Row16R40Envelope (occupancy term_le_occupancy word)

/-- Real right endpoints for the decreasing word arities in the G15 mesh. -/
noncomputable def g15RankCut (s : ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => min s (2 * s / (word m j : ℝ))

/-- The occupancy integral with the two-label cap below `4s-1`. -/
noncomputable def g15RankIntegral (e : ℕ) (s : ℝ) : ℝ :=
  let m := (e + 1) / 2
  let cut := g15RankCut s m
  let D := 4 * s - 1
  let cap j := occupancy e 60 m (word m j)
  (∑ j ∈ Finset.range m, (min (cap j) 2 : ℕ) * (min D (cut (j + 1)) - min D (cut j))) +
    ∑ j ∈ Finset.range m, (cap j : ℝ) * (max 0 (cut (j + 1) - D) - max 0 (cut j - D))

private theorem g15RankCut_mono {s : ℝ} (hs : 0 ≤ s) (m : ℕ) : Monotone (g15RankCut s m) := by
  intro i j hij
  cases i with
  | zero =>
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_min hs (div_nonneg (by positivity) (Nat.cast_nonneg _))
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      have hw : word m j ≤ word m i := max_le_max_left _ (by omega)
      exact min_le_min_left _ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * s)
        (by unfold word; positivity) (Nat.cast_le.mpr hw))

private theorem g15RankCut_last {s : ℝ} (hs : 0 ≤ s) {m : ℕ} (hm : 0 < m) :
    g15RankCut s m m = s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [g15RankCut, show word (m + 1) m = 1 by unfold word; omega, Nat.cast_one, div_one]
  exact min_eq_left (by linarith only [hs])

private theorem g15RankCut_budget (s : ℝ) (m j : ℕ) :
    (word m j : ℝ) * g15RankCut s m (j + 1) ≤ 2 * s := by
  have hw : (0 : ℝ) < word m j := by unfold word; positivity
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hw.le).trans_eq (by field_simp)

/-- Packed positive-mass labels have the ordinary occupancy caps, and at most
two labels including zero have physical cost below `4s-1`. -/
theorem g15_exists_labelWidths {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n) (he : 0 < e)
    (hs₀ : 11 / 40 ≤ s) (hs₁ : s ≤ 19 / 60)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hC₀ : 0 ∈ C)
    (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (htail : ∀ c ∈ C, LabelTail U S e c (1 - 2 * s)) :
    ∃ (V : Finset (ZMod e)) (z : ZMod e → ℝ),
      (∀ r ∈ V, 0 ≤ z r) ∧ (e : ℝ) * P s ≤ ∑ r ∈ V, max 0 (s - z r) ∧
      (V.filter fun r => z r < 4 * s - 1).card ≤ 2 ∧
      ∀ (h : ℕ) (t : ℝ), 0 < h → (h : ℝ) * t ≤ 2 * s →
        (V.filter fun r => z r < t).card ≤ occupancy e 60 ((e + 1) / 2) h := by
  classical
  let _ : NeZero e := ⟨he.ne'⟩
  have hs : 0 ≤ s := by linarith only [hs₀]
  have hH : 0 ≤ 1 - 2 * s := by linarith only [hs₁]
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs e
  let V := (Finset.univ : Finset (ZMod e)).filter fun r => r = 0 ∨ 0 < μ r
  let z (r : ZMod e) := if r = 0 then 0 else lam r
  let E (t : ℝ) := V.filter fun r => z r < t
  have hz (r : ZMod e) (hr : r ∈ V) : 0 ≤ z r := by
    by_cases h₀ : r = 0
    · simp [z, h₀]
    · have hμ := (Finset.mem_filter.mp hr).2.resolve_left h₀
      rw [show z r = lam r from ite_eq_right h₀]
      exact ha.trans (labelPacking he hP hs hL hμ).2
  have hE₀ {t : ℝ} (ht : 0 < t) : 0 ∈ E t := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, by simpa [z] using ht⟩
  have hcost {t : ℝ} (ht : 0 < t) (r : ZMod e) (hr : r ∈ E t) : ∃ c < t, LabelCost U S e r c := by
    obtain ⟨hrV, hrlt⟩ := Finset.mem_filter.mp hr
    by_cases hr₀ : r = 0
    · subst r
      exact ⟨0, ht, labelCost_zero e⟩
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
        have hle := labelMass_le_width he hP hs hL 0
        have hle₀ := max_le hs (sub_le_self s ha)
        simpa only [z, ite_eq_left rfl, sub_zero, max_eq_right hs] using hle.trans hle₀
      · have hμ := (Finset.mem_filter.mp hr).2.resolve_left h₀
        rw [show z r = lam r from ite_eq_right h₀]
        exact le_max_of_le_right (by linarith only [(labelPacking he hP hs hL hμ).1])
    · have hn : ¬ 0 < μ r := fun h => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)
      exact le_antisymm (le_of_not_gt hn) (labelMass_nonneg hL r)
  · have hD : 0 < 4 * s - 1 := by linarith only [hs₀]
    have hT₀ : 0 ∈ C + C := by simpa only [add_zero] using Finset.add_mem_add hC₀ hC₀
    have hCC := T2.halfSupport_double_card hC₀ hcard hmiss
    have htail₂ (r : ZMod e) (hr : r ∈ C + C) : LabelTail U S e r (2 - 4 * s) := by
      obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hr
      have h := T2.labelTail_add_labelTail hP.le_atTop hH hH (htail p hp) (htail q hq)
      simpa only [show (1 - 2 * s) + (1 - 2 * s) = 2 - 4 * s by ring] using h
    obtain ⟨f, hf, hfe, hfk, _, hE⟩ := r40_rank_occupancy (h := 1) (k := 2) (H := 2 - 4 * s) hP he Nat.one_pos
      (by linarith only [hs₁]) (by push_cast; linarith) hb hT₀ (hE₀ hD) hCC htail₂ (hcost hD)
    have heodd : Odd e := ⟨C.card, by omega⟩
    obtain ⟨v, hv⟩ := Odd.of_dvd_nat heodd hfe
    have hf₁ : f = 1 := by omega
    simpa only [hf₁, Nat.div_one, Nat.reduceSub, Nat.reduceAdd, Nat.one_mul] using hE
  · intro h t hh hbudget
    by_cases ht : 0 < t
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

/-- A saturated G15 half pair bounds the entire profile by the checked
rank integral. The use of actual windows permits zero limiting minimum. -/
theorem g15_profile_le_rankIntegral {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n) (he : 0 < e)
    (hs₀ : 11 / 40 ≤ s) (hs₁ : s ≤ 19 / 60)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hC₀ : 0 ∈ C)
    (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (htail : ∀ c ∈ C, LabelTail U S e c (1 - 2 * s)) :
    (e : ℝ) * P s ≤ g15RankIntegral e s := by
  obtain ⟨V, z, hz, hmass, hearly, hcap⟩ := g15_exists_labelWidths hP h60 he hs₀ hs₁ hb hC₀ hcard hmiss htail
  let m := (e + 1) / 2
  have hm : 0 < m := by dsimp [m]; omega
  have hs : 0 ≤ s := by linarith only [hs₀]
  have hlast := g15RankCut_last hs hm
  have hD₀ : 0 ≤ 4 * s - 1 := by linarith only [hs₀]
  have hD₁ : 4 * s - 1 ≤ g15RankCut s m m := by rw [hlast]; linarith only [hs₁]
  have h := width_le_splitRectangles V z (g15RankCut s m) m hD₀ hD₁ (g15RankCut_mono hs m) rfl hz
    (fun j => occupancy e 60 m (word m j)) 2
    (fun j _ => hcap (word m j) (g15RankCut s m (j + 1)) (by unfold word; positivity)
      (g15RankCut_budget s m j)) hearly
  rw [hlast] at h
  exact hmass.trans h

end Erdos361.Row16
