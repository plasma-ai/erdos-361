module

public import Erdos361.UpperBound.Rows.Row16.G15RetainedNine
import Erdos361.UpperBound.General.ConductorBounds
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The prime-order zero-conductor widths in G15 -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row16

private theorem word_cost_weaken {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {p : ℕ} {r : ZMod p} {u v : ℝ} (h : u ≤ v) (hc : LabelCost U S p r u) :
    LabelCost U S p r v := by
  obtain ⟨m, hm, hbound⟩ := hc
  refine ⟨m, hm, fun ε hε => ?_⟩
  filter_upwards [hbound ε hε] with n hn
  exact hn.trans (mul_le_mul_of_nonneg_right (show u + ε ≤ v + ε by linarith only [h])
    (Nat.cast_nonneg n))

private theorem prime_word {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a C : ℝ} {p k : ℕ} [Fact p.Prime] {b : ZMod p}
    (hP : StandingProfile U S P a) (hb : ∀ᶠ n : ℕ in U, (n : ZMod p) = b)
    (hC : 0 ≤ C) (htail : LabelTail U S p 0 C) (hk : 1 ≤ k)
    (A : Fin k → Finset (ZMod p)) (hzero : ∀ i, 0 ∈ A i) (j : Fin k → ℕ) (w : Fin k → ℝ)
    (hcard : ∀ i, j i + 1 ≤ (A i).card) (hrank : p - 1 ≤ ∑ i, j i)
    (hcost : ∀ i r, r ∈ A i → LabelCost U S p r (w i)) : 1 - C ≤ ∑ i, w i := by
  classical
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hcard i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hsum
  have hgrowth := Shared.cauchyDavenportMulti p k A hk (fun i => ⟨0, hzero i⟩)
  have hsize : p ≤ (OpenMathAgents.sumFinset A).card := by
    rw [min_eq_left (by omega)] at hgrowth
    exact hgrowth
  have hall : OpenMathAgents.sumFinset A = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [ZMod.card p]
    have hupper : (OpenMathAgents.sumFinset A).card ≤ p := by
      simpa only [ZMod.card p] using Finset.card_le_univ (OpenMathAgents.sumFinset A)
    exact le_antisymm hupper hsize
  have hmem : b ∈ OpenMathAgents.sumFinset A := by rw [hall]; exact Finset.mem_univ b
  obtain ⟨r, hr, hsumr⟩ := (OpenMathAgents.mem_sumFinset_iff A b).mp hmem
  exact g15_word_budget hP hb hC htail r w (fun i => hcost i (r i) (hr i)) hsumr

/-- The two surviving prime orders need only the first three nonzero
ranks. Their cumulative lower costs give the full-zero ramp widths in this strip. -/
theorem g15_prefix_prime {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s C : ℝ} {p : ℕ} [Fact p.Prime] (hP : StandingProfile U S P a)
    (hp : p = 11 ∨ p = 13) (hs : 11 / 40 ≤ s) (hC : 0 ≤ C)
    (hbudget : 3 * s < 1 - C) (hwidth : 3 * (1 - C) / ((p : ℝ) - 1) ≤ s)
    (htail : LabelTail U S p 0 C) :
    P s ≤ (4 * s - 6 * (1 - C) / ((p : ℝ) - 1)) / (p : ℝ) := by
  classical
  have hp₀ : 0 < p := (Fact.out : p.Prime).pos
  let _ : NeZero p := ⟨hp₀.ne'⟩
  have hs₀ : 0 ≤ s := by linarith only [hs]
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale (fun _ => by positivity)
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs₀ p
  obtain ⟨b, hb⟩ := eventually_targetLabel U p
  let Q := Finset.univ.filter fun r : ZMod p => r ≠ 0 ∧ 0 < μ r
  have hQ₀ : 0 ∉ Q := by simp [Q]
  let E := (Q.equivFinOfCardEq rfl).symm
  let σ := Tuple.sort (fun i : Fin Q.card => lam (E i).1)
  let r (i : Fin Q.card) : ZMod p := (E (σ i)).1
  let v (i : ℕ) : ℝ := if hi : i < Q.card then lam (r ⟨i, hi⟩) else 0
  have hmono : Monotone (fun i : Fin Q.card => lam (r i)) :=
    Tuple.monotone_sort (fun i : Fin Q.card => lam (E i).1)
  have hinj : Function.Injective r := Subtype.val_injective.comp (E.injective.comp σ.injective)
  have hmem (i : Fin Q.card) : r i ∈ Q := (E (σ i)).2
  have hpos (i : Fin Q.card) : 0 < μ (r i) := (Finset.mem_filter.mp (hmem i)).2.2
  have hpacking (i : Fin Q.card) := labelPacking hp₀ hP hs₀ hL (hpos i)
  have hQ : Q.card ≤ 3 := by
    by_contra! h
    let A := insert 0 Q
    have hcard : 5 ≤ A.card := by rw [Finset.card_insert_of_notMem hQ₀]; omega
    have hcost (z : ZMod p) (hz : z ∈ A) : LabelCost U S p z s := by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact word_cost_weaken hs₀ (labelCost_zero p)
      · have hm := (Finset.mem_filter.mp hz).2.2
        exact word_cost_weaken (by linarith only [(labelPacking hp₀ hP hs₀ hL hm).1, hm])
          (labelCost_of_leastScale hP.le_atTop hL hm)
    have hh := prime_word hP hb hC htail (k := 3) (by decide) (fun _ => A)
      (fun _ => Finset.mem_insert_self _ _) (fun _ => 4) (fun _ => s) (fun _ => hcard)
      (by simp; omega) (fun _ => hcost)
    simp [nsmul_eq_mul] at hh
    linarith only [hh, hbudget]
  have hrank {k : ℕ} (hk : 1 ≤ k) (j : Fin k → ℕ) (hj : ∀ i, j i < Q.card)
      (hrk : p - 1 ≤ ∑ i, (j i + 1)) : 1 - C ≤ ∑ i, v (j i) := by
    let J (i : Fin k) : Fin Q.card := ⟨j i, hj i⟩
    let A (i : Fin k) := insert 0 ((Finset.Iic (J i)).image r)
    have hcard (i : Fin k) : j i + 1 + 1 ≤ (A i).card := by
      have hnot : 0 ∉ (Finset.Iic (J i)).image r := by
        rintro hi
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hi
        exact hQ₀ (ht ▸ hmem t)
      change _ ≤ (insert 0 ((Finset.Iic (J i)).image r)).card
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj, Fin.card_Iic]
    have hcost (i : Fin k) (z : ZMod p) (hz : z ∈ A i) : LabelCost U S p z (v (j i)) := by
      rw [show v (j i) = lam (r (J i)) by simp [v, J, hj i]]
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact word_cost_weaken (ha.trans (hpacking (J i)).2) (labelCost_zero p)
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
        exact word_cost_weaken (hmono (Finset.mem_Iic.mp ht))
          (labelCost_of_leastScale hP.le_atTop hL (hpos t))
    exact prime_word hP hb hC htail hk A (fun _ => Finset.mem_insert_self _ _)
      (fun i => j i + 1) (fun i => v (j i)) hcard hrk hcost
  have hpure {k : ℕ} (hk : 1 ≤ k) (j : ℕ) (hj : j < Q.card) (hrk : p - 1 ≤ k * (j + 1)) :
      1 - C ≤ (k : ℝ) * v j := by
    simpa [nsmul_eq_mul] using hrank hk (fun _ : Fin k => j) (fun _ => hj)
      (by simpa [nsmul_eq_mul] using hrk)
  have hsum := sum_labelMass hP.toIsProfile hL
  have hzero := (labelMass_le_width hp₀ hP hs₀ hL 0).trans (max_le hs₀ (by linarith only [ha]))
  have hcover : ∑ z : ZMod p, μ z = μ 0 + ∑ i : Fin Q.card, μ (r i) := by
    have hcover' : ∑ z : ZMod p, μ z = μ 0 + ∑ z ∈ Q, μ z := by
      rw [← Finset.sum_insert hQ₀]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro z _ hz
      have hz₀ : z ≠ 0 := fun h => hz (h ▸ Finset.mem_insert_self _ _)
      have hzμ : ¬ 0 < μ z := fun hm => hz (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₀, hm⟩))
      exact le_antisymm (le_of_not_gt hzμ) (labelMass_nonneg hL z)
    rw [hcover', ← Finset.sum_coe_sort]
    congr 1
    exact (Equiv.sum_comp (σ.trans E) (fun z : Q => μ z.1)).symm
  have hwidthPacked : ∑ i : Fin Q.card, μ (r i) ≤ ∑ j ∈ Finset.range Q.card, (s - v j) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum
    intro i _
    have h := (hpacking i).1
    simp only [v, i.isLt, dite_eq_left]
    linarith only [h]
  rw [hcover] at hsum
  have hmass : (p : ℝ) * P s ≤ s + ∑ j ∈ Finset.range Q.card, (s - v j) := by
    linarith only [hsum, hzero, hwidthPacked]
  apply (le_div_iff₀ (Nat.cast_pos.mpr hp₀)).mpr
  rw [mul_comm]
  apply hmass.trans
  have hT : 1 - C ≤ 1 := by linarith only [hC]
  rcases show Q.card = 0 ∨ Q.card = 1 ∨ Q.card = 2 ∨ Q.card = 3 by omega with
    h₀ | h₁ | h₂ | h₃
  · rw [h₀]
    rcases hp with rfl | rfl <;> norm_num <;> linarith only [hs, hT]
  · have hcost := hpure (k := p - 1) (by omega) 0 (by omega) (by simp)
    rw [h₁]
    rcases hp with rfl | rfl <;> norm_num [Finset.sum_range_succ] at hcost ⊢ <;>
      linarith only [hs, hT, hcost]
  · have hcost₀ := hpure (k := p - 1) (by omega) 0 (by omega) (by simp)
    have hcost₁ := hpure (k := (p - 1) / 2) (by omega) 1 (by omega) (by omega)
    rw [h₂]
    rcases hp with rfl | rfl <;> norm_num [Finset.sum_range_succ] at hcost₀ hcost₁ hwidth ⊢ <;>
      linarith only [hwidth, hcost₀, hcost₁]
  · have hcost₀ := hpure (k := p - 1) (by omega) 0 (by omega) (by simp)
    rw [h₃]
    rcases hp with rfl | rfl
    · have hcost := hrank (k := 4) (by decide) ![1, 1, 2, 2] (by
        intro i
        fin_cases i <;> norm_num [h₃]) (by norm_num [Fin.sum_univ_succ])
      norm_num [Finset.sum_range_succ, Fin.sum_univ_succ] at hcost₀ hcost ⊢
      linarith only [hcost₀, hcost]
    · have hcost₁ := hpure (k := 6) (by decide) 1 (by omega) (by decide)
      have hcost₂ := hpure (k := 4) (by decide) 2 (by omega) (by decide)
      norm_num [Finset.sum_range_succ] at hcost₀ hcost₁ hcost₂ ⊢
      linarith only [hcost₀, hcost₁, hcost₂]

end Erdos361.Row16
