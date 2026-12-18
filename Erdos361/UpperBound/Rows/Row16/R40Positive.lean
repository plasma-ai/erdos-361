module

public import Erdos361.Certificates.Row16R40Cells.RecordedCover
import Erdos361.UpperBound.Rows.Row16.R40Donor
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical assembly of the positive minimum cells of R40 -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Row16

open Shared
open Certificates (NQ)
open Certificates.Row16R40Cells

private theorem sum_list_indicators {α : Type*} (xs : List α) (p : α → Bool) (w : ℝ) :
    (xs.map fun x => if p x then w else 0).sum = ((xs.filter p).length : ℝ) * w := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h, ih, add_mul, add_comm]

private theorem swap_sums {α : Type*} (xs : List α) (I : Finset ℕ) (f : α → ℕ → ℝ) :
    ∑ i ∈ I, (xs.map fun x => f x i).sum = (xs.map fun x => ∑ i ∈ I, f x i).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private theorem soloRate_val (runs : List SoloRun) :
    ((soloRate runs).val : ℝ) = (runs.map fun r => (r.count : ℝ) * pureRate r.arity).sum := by
  induction runs with
  | nil => simp [soloRate, NQ.val_ofNat]
  | cons r runs ih =>
    simp only [soloRate, NQ.val_add, NQ.val_nsmul, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast,
      pureRate, List.map_cons, List.sum_cons, ih]

private theorem pairedTotal_val (ps : List PairSlot) :
    ((pairedTotal ps).val : ℝ) = (ps.map fun p => pairRate p.arity).sum := by
  induction ps with
  | nil => simp [pairedTotal, NQ.val_ofNat]
  | cons p ps ih => simp only [pairedTotal, NQ.val_add, Rat.cast_add, val_pairedRate, List.map_cons, List.sum_cons, ih]

private theorem matching_mass {L U a : ℝ} {c : Cell} (h : PositiveBounds L U a c) (w : ℕ → ℝ)
    (hr : ∀ r ∈ c.runs, ∀ i, r.start ≤ i → i < r.start + r.count → w i ≤ pureRate r.arity * a)
    (hp : ∀ p ∈ c.pairs, w p.first + w p.second ≤ pairRate p.arity * a) :
    ∑ i ∈ Finset.range c.count, w i ≤ c.rate.val * a := by
  classical
  let I := Finset.range c.count
  let f (r : SoloRun) (i : ℕ) := if inRun i r then w i else 0
  let g (p : PairSlot) (i : ℕ) := if inPair i p then w i else 0
  have hsum : ∑ i ∈ I, w i = (c.runs.map fun r => ∑ i ∈ I, f r i).sum +
      (c.pairs.map fun p => ∑ i ∈ I, g p i).sum := by
    rw [← swap_sums, ← swap_sums, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp [f, g]
    rw [sum_list_indicators, sum_list_indicators, ← add_mul, ← Nat.cast_add,
      h.ownership i (Finset.mem_range.mp hi), Nat.cast_one, one_mul]
  have hsolo : ∀ r ∈ c.runs, ∑ i ∈ I, f r i ≤ ((r.count : ℝ) * pureRate r.arity) * a := by
    intro r hm
    have hRange : I.filter (fun i => inRun i r = true) = Finset.Ico r.start (r.start + r.count) := by
      ext i
      simp only [I, Finset.mem_filter, Finset.mem_range, inRun, Bool.and_eq_true, Nat.ble_eq,
        Nat.blt_eq, Nat.add_eq, Finset.mem_Ico]
      have := (h.runs r hm).2.1
      omega
    dsimp [f]
    rw [← Finset.sum_filter, hRange]
    calc (∑ i ∈ Finset.Ico r.start (r.start + r.count), w i) ≤
        ∑ _i ∈ Finset.Ico r.start (r.start + r.count), pureRate r.arity * a := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact hr r hm i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2
      _ = (r.count : ℝ) * pureRate r.arity * a := by
        simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_assoc]
  have hpair : ∀ p ∈ c.pairs, ∑ i ∈ I, g p i ≤ pairRate p.arity * a := by
    intro p hm
    have hpair := h.pairs p hm
    have hRange : I.filter (fun i => inPair i p = true) = {p.first, p.second} := by
      ext i
      simp only [I, Finset.mem_filter, Finset.mem_range, inPair, Bool.or_eq_true,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h₁ | h₂⟩
        · exact Or.inl (Nat.eq_of_beq_eq_true h₁)
        · exact Or.inr (Nat.eq_of_beq_eq_true h₂)
      · rintro (rfl | rfl)
        · exact ⟨hpair.1.trans hpair.2.1, Or.inl (Nat.beq_refl _)⟩
        · exact ⟨hpair.2.1, Or.inr (Nat.beq_refl _)⟩
    dsimp [g]
    rw [← Finset.sum_filter, hRange, Finset.sum_insert (by simp [hpair.1.ne]), Finset.sum_singleton]
    exact hp p hm
  have hr' := List.sum_le_sum (l := c.runs) hsolo
  have hp' := List.sum_le_sum (l := c.pairs) hpair
  rw [List.sum_map_mul_right] at hr' hp'
  rw [hsum, Cell.rate, NQ.val_add, Rat.cast_add, soloRate_val, pairedTotal_val, add_mul]
  exact add_le_add hr' hp'

private theorem telescope_windows (P : ℝ → ℝ) (a top : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, windowMass P a (top - (i : ℝ) * a) = P top - P (top - n * a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, windowMass]
    rw [show top - (n : ℝ) * a - a = top - (n + 1 : ℕ) * a by push_cast; ring]
    ring

/-- Apply the certified matching and translated donor to a selected positive cell.
The remaining inputs are the retained prefix cap and the uniform pure-word rates. -/
theorem r40_positive_from_cell {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n) (ha : 0 < a)
    (sel : Selection s a) (hPrefix : P sel.cell.p.val ≤ sel.cell.prefixCost.val)
    (hPure : ∀ (h : ℕ) (t : ℝ), 3 ≤ h → h ≤ 15 → 0 ≤ t → t ≤ sel.upper.val →
      (h : ℝ) * t ≤ 1 + a → windowMass P a t ≤ pureRate h * a) :
    P s ≤ (2 * s - 1 / 6) / 7 := by
  let c := sel.cell
  let upper : ℝ := sel.upper.val
  let v : ℝ := c.top.val
  let b := v - (c.count : ℝ) * a
  let p : ℝ := c.p.val
  have hramp := sel.bounds
  have hpos : ∀ᶠ n in U, 0 < leastPositive (S n) := by
    filter_upwards [hP.scale.eventually (lt_mem_nhds ha)] with n hn
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_div] at hn
    exact (lt_irrefl 0) hn
  have hy := leastPositive_actualPeriod hP ha
  have hz (i : ℕ) (hi : i < c.count) : 0 ≤ v - i * a := by
    have hcast : (i : ℝ) ≤ c.count := by exact_mod_cast hi.le
    have hmono := mul_le_mul_of_nonneg_right hcast ha.le
    linarith [hramp.minimum_le]
  have ht (i : ℕ) : v - i * a ≤ upper := by
    exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg i) ha.le)).trans hramp.top_le
  have hW := matching_mass hramp (fun i => windowMass P a (v - i * a))
    (fun r hr i hlo hhi => hPure r.arity _ (hramp.runs r hr).2.2.1 (hramp.runs r hr).2.2.2.1
      (hz i (hhi.trans_le (hramp.runs r hr).2.1)) (ht i) ((hramp.runs r hr).2.2.2.2 i hlo hhi).le)
    (fun q hq => by
      have hQ := hramp.pairs q hq
      have hrate := r40_pair_window hP hy h60 hQ.2.2.1 hQ.2.2.2.1
        (hz q.second hQ.2.1) (u := v - q.second * a) (v := v - q.first * a)
        (by have hf : (q.first : ℝ) ≤ q.second := by exact_mod_cast hQ.1.le
            linarith [mul_le_mul_of_nonneg_right hf ha.le])
        (by linarith [hQ.2.2.2.2])
      simpa only [add_comm] using hrate)
  rw [telescope_windows] at hW
  have hSliver : P upper - P v ≤ (c.sliverCost.val : ℝ) := by
    rcases hramp.sliver with ⟨_, hs⟩ | ⟨_, hs, hc⟩
    · exact (profile_sub_le hP.toIsProfile hramp.top_le).trans hs
    · have hU : upper ≤ 8 / 29 := sel.upperBound
      have hsum : (∑ i ∈ Finset.range c.sliverSteps, windowMass P a (upper - i * a)) ≤
          (pureRate 3 * c.sliverSteps : ℝ) * a := by
        calc (∑ i ∈ Finset.range c.sliverSteps, windowMass P a (upper - i * a)) ≤
            ∑ _i ∈ Finset.range c.sliverSteps, pureRate 3 * a := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases hi : 0 ≤ upper - (i : ℝ) * a
              · have huw : upper - (i : ℝ) * a ≤ upper := sub_le_self _ (by positivity)
                exact hPure 3 _ (by decide) (by decide) hi huw (by norm_num; linarith)
              · unfold windowMass
                have ht₀ : upper - (i : ℝ) * a ≤ 0 := le_of_not_ge hi
                rw [profile_of_nonpos hP.toIsProfile ht₀,
                  profile_of_nonpos hP.toIsProfile (by linarith : upper - (i : ℝ) * a - a ≤ 0), sub_zero]
                exact mul_nonneg (Rat.cast_nonneg.mpr (NQ.val_nonneg _)) ha.le
          _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      rw [telescope_windows] at hsum
      have hmono := profile_monotone hP.toIsProfile (show upper - c.sliverSteps * a ≤ v by linarith)
      linarith only [hsum, hmono, hc]
  have hp : 0 ≤ p := Rat.cast_nonneg.mpr (NQ.val_nonneg _)
  have hkeep : c.retain = true → p = 0 := by
    intro hr
    have hn : c.p.num = 0 := Nat.eq_of_beq_eq_true hr
    simp [p, NQ.val, hn]
  have hD := r40_donor_bound hP (h60.and hpos) hp hramp.prefix_le hkeep hramp.donor
  have hmass : P upper ≤ ramp sel.lower.val := by
    change P b - P p ≤ _ at hD
    change P v - P b ≤ _ at hW
    linarith only [hD, hW, hSliver, hPrefix]
  have hlast : (2 * (sel.lower.val : ℝ) - 1 / 6) / 7 ≤ (2 * s - 1 / 6) / 7 := by
    linarith [sel.cutoffLower]
  exact ((profile_monotone hP.toIsProfile sel.cutoffUpper).trans hmass).trans hlast

/-- The positive minimum range is bounded once the recorded prefixes and uniform pure rates are available. -/
theorem r40_positive_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (hs₀ : 31 / 120 ≤ s) (hs₁ : s ≤ 8 / 29) (ha : 1 / 1000 ≤ a) (has : a ≤ s / 2)
    (hPrefix : ∀ sel : Selection s a, Recorded sel → P sel.cell.p.val ≤ sel.cell.prefixCost.val)
    (hPure : ∀ sel : Selection s a, Recorded sel → ∀ (h : ℕ) (t : ℝ),
      3 ≤ h → h ≤ 15 → 0 ≤ t → t ≤ sel.upper.val → (h : ℝ) * t ≤ 1 + a →
        windowMass P a t ≤ pureRate h * a) : P s ≤ (2 * s - 1 / 6) / 7 := by
  obtain ⟨sel, hsel⟩ := positive_recorded_cell_cover hs₀ hs₁ ha has
  exact r40_positive_from_cell hP h60 (by linarith) sel (hPrefix sel hsel) (hPure sel hsel)

end Erdos361.Row16
