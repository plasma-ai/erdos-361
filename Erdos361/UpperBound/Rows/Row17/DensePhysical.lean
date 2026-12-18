module

public import Erdos361.UpperBound.Rows.Row17.ZeroClass
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The last missing zero-class element and the dense word-cost rows -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Row17

/-- A zero-class tail below the cutoff has a last missing height. At this height
the zero label's packing bound loses half the height, and the tail still starts
with arbitrary positive slack. -/
theorem exists_denseZeroWidth {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s C : ℝ} {d : ℕ} {μ lam : ZMod d → ℝ}
    (hP : StandingProfile U S P a) (hL : LabelProfile U S s d μ lam)
    (hd : 0 < d) (hC₀ : 0 ≤ C) (hCs : C ≤ s) (hC₁ : C < 1)
    (htail : LabelTail U S d 0 C) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ C ∧ μ 0 ≤ s - z / 2 ∧ LabelTail U S d 0 z := by
  classical
  let D (n : ℕ) := (Finset.Icc 0 n).filter fun x => d ∣ x ∧ x ∉ S n
  let v (n : ℕ) := (D n).sup id
  have hmax (n : ℕ) : v n ≤ n := Finset.sup_le fun x hx =>
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
  have hmem (n : ℕ) (hn : 0 < v n) : v n ∈ D n := by
    have hne : (D n).Nonempty := by
      by_contra h
      simp [v, Finset.not_nonempty_iff_eq_empty.mp h] at hn
    simpa [v] using (Finset.sup_mem_of_nonempty (f := id) hne)
  obtain ⟨z, hz₀, _, hv⟩ := Shared.boundedTendsto U (fun n => (v n : ℝ) / n) 0 1
    (by
      filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
      refine ⟨by positivity, (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr ?_⟩
      rw [one_mul]
      exact_mod_cast hmax n)
  have hCs' : z ≤ C := by
    apply le_of_forall_pos_le_add
    intro ε hε
    apply le_of_tendsto_of_tendsto hv tendsto_const_nhds
    filter_upwards [htail ε hε, hP.le_atTop (eventually_gt_atTop 0)] with n ht hn
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
    by_cases hpos : 0 < v n
    · have h := (Finset.mem_filter.mp (hmem n hpos)).2
      exact (lt_of_not_ge fun hlarge =>
        h.2 (ht _ ((ZMod.natCast_eq_zero_iff _ _).mpr h.1) hlarge)).le
    · rw [Nat.eq_zero_of_not_pos hpos, Nat.cast_zero]
      exact mul_nonneg (add_nonneg hC₀ hε.le) (Nat.cast_nonneg _)
  have hnewTail : LabelTail U S d 0 z := by
    intro ε hε
    let δ := (1 - C) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith only [hC₁]
    have hδC : C + δ ≤ 1 := by dsimp [δ]; linarith only [hC₁]
    filter_upwards [htail δ hδ, hv.eventually (gt_mem_nhds (lt_add_of_pos_right z hε)),
      hP.le_atTop (eventually_gt_atTop 0)] with n ht hsmall hn
    intro x hx hlarge
    by_cases hxn : x ≤ n
    · by_contra hxS
      have hxD : x ∈ D n := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hxn⟩, (ZMod.natCast_eq_zero_iff _ _).mp hx, hxS⟩
      have hxv : (x : ℝ) ≤ v n := Nat.cast_le.mpr (Finset.le_sup (f := id) hxD)
      exact (hxv.trans_lt (((div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hsmall).trans_le hlarge)).false
    · exact ht x hx ((mul_le_mul_of_nonneg_right hδC (Nat.cast_nonneg n)).trans
        (by simpa only [one_mul] using Nat.cast_le.mpr (le_of_not_ge hxn)))
  refine ⟨z, hz₀, hCs', ?_, hnewTail⟩
  by_cases hz : z = 0
  · rw [hz, zero_div, sub_zero]
    have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
    exact (labelMass_le_width hd hP (hC₀.trans hCs) hL 0).trans
      (max_le (hC₀.trans hCs) (sub_le_self _ ha))
  · have hzpos : 0 < z := lt_of_le_of_ne hz₀ (Ne.symm hz)
    have homit : ∀ᶠ n in U, ¬ MemInt (S n) (v n : ℤ) ∧ (d : ℤ) ∣ (v n : ℤ) := by
      filter_upwards [hv.eventually (lt_mem_nhds hzpos)] with n hn
      have hpos : 0 < v n := by
        by_contra! h
        simp [Nat.eq_zero_of_le_zero h] at hn
      have hh := (Finset.mem_filter.mp (hmem n hpos)).2
      refine ⟨?_, by exact_mod_cast hh.1⟩
      rintro ⟨j, hj, heq⟩
      have hvj : j = v n := by exact_mod_cast heq
      exact hh.2 (hvj ▸ hj)
    have hlim : Tendsto (fun n => ((v n : ℤ) : ℝ) / n) U (𝓝 z) := by simpa using hv
    have hbound := zeroClass_reflection hP.le_atTop hd (hC₀.trans hCs) hL homit hlim
    exact hbound.trans (max_le (by linarith only [hCs', hCs]) le_rfl)

/-- A word reaching the target has cost at least the complement of the last missing
zero-class height. The cost-zero member of label zero may occupy a slot. -/
theorem dense_word_cost {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a z : ℝ} {d k : ℕ} {b : ZMod d} {r : Fin k → ZMod d} {w : Fin k → ℝ}
    (hP : StandingProfile U S P a) (hz : 0 ≤ z)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = b) (hZ : LabelTail U S d 0 z)
    (hcost : ∀ i, LabelCost U S d (r i) (w i)) (hsum : ∑ i, r i = b) :
    1 - z ≤ ∑ i, w i := by
  have htarget := labelTail_add_labelCost hz hZ (labelCost_sum hcost)
  rw [zero_add, hsum] at htarget
  linarith only [one_le_of_labelTail_target hP hb htarget]

end Erdos361.Row17
