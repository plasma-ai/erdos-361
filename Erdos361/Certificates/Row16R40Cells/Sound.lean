module

public import Erdos361.Certificates.Row16R40Cells.DonorSound
public import Erdos361.UpperBound.Rows.Row16.R40Pure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Real-valued budgets and interval coverage of the R40 positive cells -/

@[expose] public section

namespace Erdos361.Certificates.Row16R40Cells

open Row15Cells (Affine)
open Erdos361.Row16 (R40DonorGates pureRate pairRate pairRateFraction)

/-- The prefix mass benchmark at the left endpoint of a cutoff block. -/
noncomputable def ramp (s : ℝ) : ℝ := (2 * s - 1 / 6) / 7

/-- Value of the benchmark when the cutoff is at least one quarter. -/
theorem val_rampQ {s : NQ} (hs : (1 / 4 : ℝ) ≤ s.val) : (rampQ s).val = ramp s.val := by
  have hv : (0 : ℝ) ≤ 2 * (s.val : ℝ) - 1 / 6 := by linarith
  rw [rampQ, NQ.val_divNat, NQ.val_tsub, NQ.val_nsmul, NQ.val_ofFrac _ (by decide : 0 < 6)]
  push_cast
  unfold ramp
  rw [max_eq_left hv]

/-- The paired rate used in the window sums agrees with `pairRate`. -/
@[simp] theorem val_pairedRate (h : ℕ) : (pairedRate h).val = pairRate h := by
  have hden : 0 < (pairRateFraction h).2 := by unfold pairRateFraction; split <;> decide
  rw [pairedRate, NQ.val_ofFrac _ hden]
  push_cast
  rfl

/-- The certificate describes the real sliver, matching and donor budgets on its cell. -/
structure PositiveBounds (L U a : ℝ) (c : Cell) : Prop where
  /-- The checked top does not exceed the upper cutoff. -/
  top_le : (c.top.val : ℝ) ≤ U
  /-- The final donor starts with the whole prefix or lies strictly beyond its positive prefix. -/
  retain_iff : (c.retain = true ∧ (c.p.val : ℝ) = 0) ∨ (c.retain = false ∧ a < c.p.val)
  /-- The retained prefix lies below the donor's final endpoint. -/
  prefix_le : (c.p.val : ℝ) ≤ (c.top.val : ℝ) - c.count * a
  /-- The final donor's endpoint is at least one period. -/
  minimum_le : a ≤ (c.top.val : ℝ) - c.count * a
  /-- The sliver is charged by width or by a collection of triple windows. -/
  sliver : (c.sliverSteps = 0 ∧ U - (c.top.val : ℝ) ≤ c.sliverCost.val) ∨
    (0 < c.sliverSteps ∧ U - (c.top.val : ℝ) ≤ c.sliverSteps * a ∧
      pureRate 3 * c.sliverSteps * a ≤ c.sliverCost.val)
  /-- Each solo run remains in range and satisfies the pure-word budget. -/
  runs : ∀ r ∈ c.runs, 0 < r.count ∧ r.start + r.count ≤ c.count ∧ 3 ≤ r.arity ∧ r.arity ≤ 15 ∧
    ∀ i, r.start ≤ i → i < r.start + r.count → (r.arity : ℝ) * (c.top.val - i * a) < 1 + a
  /-- Each pair remains in range and satisfies the paired-word budget. -/
  pairs : ∀ p ∈ c.pairs, p.first < p.second ∧ p.second < c.count ∧ 2 ≤ p.arity ∧ p.arity ≤ 9 ∧
    (p.arity : ℝ) * (2 * c.top.val - (p.first + p.second) * a) < 1 + a
  /-- The pairing and solo runs own each removed index exactly once. -/
  ownership : ∀ i < c.count, (c.runs.filter (inRun i)).length + (c.pairs.filter (inPair i)).length = 1
  /-- The remaining budget and all translated Lev alternatives at the actual minimum. -/
  donor : R40DonorGates c.retain a (if c.retain then a else c.p.val)
    ((c.top.val : ℝ) - c.count * a) (ramp L - c.prefixCost.val - c.sliverCost.val - c.rate.val * a)

private theorem checkedLE {p q : NQ} (h : p.le q = true) : (p.val : ℝ) ≤ q.val :=
  Rat.cast_le.mpr ((NQ.le_iff _ _).mp h)

private theorem checkedLT {p q : NQ} (h : p.lt q = true) : (p.val : ℝ) < q.val :=
  Rat.cast_lt.mpr ((NQ.lt_iff _ _).mp h)

private theorem equalQ_sound {p q : NQ} (h : equalQ p q = true) : (p.val : ℝ) = q.val := by
  obtain ⟨h₀, h₁⟩ := Bool.and_eq_true_iff.mp h
  exact le_antisymm (checkedLE h₀) (checkedLE h₁)

private theorem checkedRuns {c : Cell} {a : ℝ} (h : c.runs.all (runOK c) = true)
    (hlo : (c.lo.val : ℝ) ≤ a) (ha : 0 ≤ a) :
    ∀ r ∈ c.runs, 0 < r.count ∧ r.start + r.count ≤ c.count ∧ 3 ≤ r.arity ∧ r.arity ≤ 15 ∧
    ∀ i, r.start ≤ i → i < r.start + r.count → (r.arity : ℝ) * (c.top.val - i * a) < 1 + a := by
  intro r hr
  have H := List.all_eq_true.mp h r hr
  simp only [runOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.add_eq] at H
  obtain ⟨⟨⟨⟨hc, hlast⟩, h₃⟩, h₁₅⟩, hb⟩ := H
  refine ⟨hc, hlast, h₃, h₁₅, ?_⟩
  intro i hi _
  have hB := checkedLT hb
  simp only [NQ.val_nsmul, NQ.val_add, NQ.val_ofNat, Rat.cast_natCast, Rat.cast_mul,
    Rat.cast_add, Nat.mul_eq, Nat.cast_mul, Nat.cast_succ] at hB
  norm_num at hB
  have hiR : (r.start : ℝ) ≤ i := by exact_mod_cast hi
  have hscale := mul_le_mul_of_nonneg_left hlo (show (0 : ℝ) ≤ r.arity * r.start + 1 by positivity)
  have hidx := mul_le_mul_of_nonneg_right hiR (mul_nonneg (Nat.cast_nonneg r.arity) ha)
  linarith only [hB, hscale, hidx]

private theorem checkedPairs {c : Cell} {a : ℝ} (h : c.pairs.all (pairOK c) = true)
    (hlo : (c.lo.val : ℝ) ≤ a) :
    ∀ p ∈ c.pairs, p.first < p.second ∧ p.second < c.count ∧ 2 ≤ p.arity ∧ p.arity ≤ 9 ∧
    (p.arity : ℝ) * (2 * c.top.val - (p.first + p.second) * a) < 1 + a := by
  intro p hp
  have H := List.all_eq_true.mp h p hp
  simp only [pairOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at H
  obtain ⟨⟨⟨⟨hc, hlast⟩, h₂⟩, h₉⟩, hb⟩ := H
  refine ⟨hc, hlast, h₂, h₉, ?_⟩
  have hB := checkedLT hb
  simp only [NQ.val_nsmul, NQ.val_add, NQ.val_ofNat, Rat.cast_natCast, Rat.cast_mul,
    Rat.cast_add, Nat.mul_eq, Nat.add_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_succ] at hB
  norm_num at hB
  have hscale := mul_le_mul_of_nonneg_left hlo
    (show (0 : ℝ) ≤ p.arity * (p.first + p.second) + 1 by positivity)
  linarith only [hB, hscale]

/-- All analytic fields of a checked positive cell hold at every minimum in the cell. -/
theorem positive_sound {L U : NQ} {c : Cell} {a : ℝ} (hL : (1 / 4 : ℝ) ≤ L.val)
    (hc : c.check L U = true) (hlo : (c.lo.val : ℝ) ≤ a) (hhi : a ≤ c.hi.val) :
    PositiveBounds L.val U.val a c := by
  simp only [Cell.check, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, htop⟩, hsliver⟩, hret⟩, hmin⟩, hprefix⟩, hruns⟩, hpairs⟩, hown⟩, hdonor⟩ := hc
  have ha : 0 ≤ a := (Rat.cast_nonneg.mpr (NQ.val_nonneg c.lo)).trans hlo
  refine ⟨checkedLE htop, ?_, ?_, ?_, ?_, checkedRuns hruns hlo ha, checkedPairs hpairs hlo, ?_, ?_⟩
  · cases h : c.retain
    · right
      simp only [h, Bool.false_or] at hret
      exact ⟨rfl, hhi.trans_lt (checkedLT hret)⟩
    · left
      have hzero : c.p.num = 0 := Nat.eq_of_beq_eq_true h
      exact ⟨rfl, by simp [NQ.val, hzero]⟩
  · have H := checkedLE hprefix
    simp only [NQ.val_add, NQ.val_nsmul, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast] at H
    linarith only [H, mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg c.count)]
  · have H := checkedLE hmin
    simp only [NQ.val_nsmul, Rat.cast_mul, Nat.cast_succ] at H
    push_cast at H
    linarith only [H, mul_le_mul_of_nonneg_left hhi (show (0 : ℝ) ≤ (c.count : ℝ) + 1 by positivity)]
  · unfold sliverOK at hsliver
    split at hsliver
    · left
      rename_i hsteps
      have H := checkedLE hsliver
      simp only [NQ.val_add, Rat.cast_add] at H
      exact ⟨Nat.eq_of_beq_eq_true hsteps, by linarith only [H]⟩
    · right
      rename_i hsteps
      have hs : 0 < c.sliverSteps := by
        by_contra! h
        exact hsteps (by simp [Nat.eq_zero_of_le_zero h])
      obtain ⟨hcover, hcost⟩ := Bool.and_eq_true_iff.mp hsliver
      have H₁ := checkedLE hcover
      have H₂ := checkedLE hcost
      simp only [NQ.val_add, NQ.val_nsmul, NQ.val_mul, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast] at H₁ H₂
      have hcoef : 0 ≤ pureRate 3 * (c.sliverSteps : ℝ) :=
        mul_nonneg (Rat.cast_nonneg.mpr (NQ.val_nonneg (Row16R40Rates.rate 3))) (Nat.cast_nonneg _)
      refine ⟨hs, ?_, ?_⟩
      · linarith only [H₁, mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg c.sliverSteps)]
      · exact (mul_le_mul_of_nonneg_left hhi hcoef).trans (by simpa only [pureRate, mul_assoc] using H₂)
  · intro i hi
    unfold ownershipOK at hown
    have H := List.all_eq_true.mp hown i (List.mem_range.mpr hi)
    exact Nat.eq_of_beq_eq_true H
  · have hg := donorOK_sound hdonor hlo hhi
    cases hret' : c.retain <;>
      simpa only [Cell.leftForm, Cell.rightForm, Cell.massForm, Affine.val_constant, Affine.val_arg,
        Affine.val_sub, Affine.val_mul, Affine.val_nsmul, val_rampQ hL, hret', Bool.cond_true,
        Bool.cond_false, Bool.false_eq_true, ite_false, ite_true, mul_comm] using hg

/-- A checked chain covers every point between its first and final endpoints. -/
theorem checkChain_sound {start finish : NQ} {cs : List Cell} {a : ℝ}
    (hc : checkChain start finish cs = true) (hstart : (start.val : ℝ) ≤ a) (hfinish : a ≤ finish.val)
    (hnonempty : cs ≠ []) : ∃ c ∈ cs, (c.lo.val : ℝ) ≤ a ∧ a ≤ c.hi.val := by
  induction cs generalizing start with
  | nil => exact (hnonempty rfl).elim
  | cons c cells ih =>
    obtain ⟨hleft, hrest⟩ := Bool.and_eq_true_iff.mp hc
    have hleft' := equalQ_sound hleft
    by_cases h : a ≤ (c.hi.val : ℝ)
    · exact ⟨c, by simp, by rwa [← hleft'], h⟩
    · by_cases hnil : cells = []
      · rw [hnil, checkChain] at hrest
        exact (h (hfinish.trans_eq (equalQ_sound hrest).symm)).elim
      · obtain ⟨d, hd, h₀, h₁⟩ := ih hrest (le_of_not_ge h) hnil
        exact ⟨d, List.mem_cons_of_mem _ hd, h₀, h₁⟩

end Erdos361.Certificates.Row16R40Cells
