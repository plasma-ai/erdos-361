module

public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.Shared.Basic
public import Erdos361.UpperBound.Outer.LowBands.Physical
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Packing rows of the label masses

The physical rows of a bounded quotient, stated on the label masses alone. A word is a list of
occupied labels; its cost is bounded through the packing `κ r ≤ t - μ r` of each label. The
rows are those of the band LPs: closure, the dense zero label, a dense label used at least three
times, and a tail at a shifted label. -/

@[expose] public section

open Filter Topology

namespace Erdos361

open Shared

/-- The packing rows of label masses `μ` modulo `d` with occupied labels `A` and target `b` at
cutoff `t`. A word is a list of occupied labels. -/
structure PackingRows (d : ℕ) (A : Finset (ZMod d)) (b : ZMod d) (t : ℝ) (μ : ZMod d → ℝ) :
    Prop where
  /-- Masses are nonnegative. -/
  nonneg : ∀ r, 0 ≤ μ r
  /-- Unoccupied labels have mass zero. -/
  zero_of_notMem : ∀ r, r ∉ A → μ r = 0
  /-- Masses are at most the cutoff. -/
  le : ∀ r, μ r ≤ t
  /-- A word with unoccupied sum packs at most one cutoff less than its length. -/
  closure : ∀ w : List (ZMod d), (∀ r ∈ w, r ∈ A) → w.sum ∉ A →
    (w.map μ).sum + t ≤ w.length * t
  /-- A word hitting the target beside a dense zero label. -/
  zero : t < 2 * μ 0 → ∀ w : List (ZMod d), (∀ r ∈ w, r ∈ A) → w.sum = b →
    2 * μ 0 + (w.map μ).sum + 1 ≤ (w.length + 2) * t
  /-- A word hitting the target with at least three copies of a dense label. -/
  lev : ∀ i, t < 2 * μ i → ∀ h : ℕ, 3 ≤ h → ∀ w : List (ZMod d), (∀ r ∈ w, r ∈ A) →
    h • i + w.sum = b → h * μ i + (w.map μ).sum + 1 ≤ (h + w.length) * t

/-- A word of occupied labels shifted by `c` hits the target only above height `C`. -/
def ShiftedRows (d : ℕ) (A : Finset (ZMod d)) (b : ZMod d) (t : ℝ) (μ : ZMod d → ℝ) (c : ZMod d)
    (C : ℝ) : Prop :=
  ∀ w : List (ZMod d), (∀ r ∈ w, r ∈ A) → c + w.sum = b → (w.map μ).sum + 1 ≤ w.length * t + C

section Profile

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ} {d : ℕ}
  {μ lam : ZMod d → ℝ} {A : Finset (ZMod d)} {b : ZMod d}

/-- The costs of a word of occupied labels are at most its length times the cutoff, less its
masses. -/
theorem sum_labelCostScale_le (hP : StandingProfile U S P a) (hd : 0 < d) (ht : 0 ≤ t)
    (hL : LabelProfile U S t d μ lam) (hA : ∀ᶠ n in U, rowResidues (S n) d ⌊t * n⌋₊ = A)
    (w : List (ZMod d)) (hw : ∀ r ∈ w, r ∈ A) :
    ∑ i : Fin w.length, labelCostScale t μ lam w[i.1] ≤ w.length * t - (w.map μ).sum := by
  have hle : ∀ i : Fin w.length, labelCostScale t μ lam w[i.1] ≤ t - μ w[i.1] := fun i => by
    have := (occupied_labelCost hP hd ht hL hA (hw _ (List.getElem_mem i.2))).2.1
    linarith
  calc ∑ i : Fin w.length, labelCostScale t μ lam w[i.1]
      ≤ ∑ i : Fin w.length, (t - μ w[i.1]) := Finset.sum_le_sum fun i _ => hle i
    _ = w.length * t - (w.map μ).sum := by
      rw [Finset.sum_sub_distrib, Fin.sum_univ_fun_getElem]
      simp

/-- **Tail row.** A tail at label `c` and height `C ≥ 0` gives the shifted rows at `c`. -/
theorem shiftedRows_of_labelTail (hP : StandingProfile U S P a) (hd : 0 < d) (ht : 0 ≤ t)
    (hL : LabelProfile U S t d μ lam) (hA : ∀ᶠ n in U, rowResidues (S n) d ⌊t * n⌋₊ = A)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = b) {c : ZMod d} {C : ℝ} (hC : 0 ≤ C)
    (htail : LabelTail U S d c C) : ShiftedRows d A b t μ c C := by
  intro w hw hsum
  have h1 := one_le_tail_add_cost hP hd ht hL hA hb hC htail (fun i : Fin w.length => w[i.1])
    (fun i => hw _ (List.getElem_mem i.2)) (by rw [Fin.sum_univ_getElem]; exact hsum)
  have h2 := sum_labelCostScale_le hP hd ht hL hA w hw
  linarith

/-- A bound holding up to every positive slack holds exactly. -/
private theorem le_of_forall_pos_slack {x y : ℝ} (h : ∀ δ : ℝ, 0 < δ → x ≤ y + δ) : x ≤ y := by
  by_contra hlt
  push Not at hlt
  have := h ((x - y) / 2) (by linarith)
  linarith

/-- **Dense-label packing row.** When a word hitting the target contains at least two copies
of a dense label, its total mass packs at least one unit below the total cutoff. -/
theorem packingLevRow_of_profile (hP : StandingProfile U S P a) (hd : 0 < d) (ht : 0 ≤ t)
    (hdvd : ∀ᶠ n in U, d ∣ leastPositive (S n)) (hL : LabelProfile U S t d μ lam)
    (hA : ∀ᶠ n in U, rowResidues (S n) d ⌊t * n⌋₊ = A) (hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = b)
    {i : ZMod d} (hdense : t < 2 * μ i) {h : ℕ} (hh : 2 ≤ h)
    (w : List (ZMod d)) (hw : ∀ r ∈ w, r ∈ A) (hsum : h • i + w.sum = b) :
    h * μ i + (w.map μ).sum + 1 ≤ (h + w.length) * t := by
  have hi : i ∈ A := by
    by_contra h
    have := labelMass_eq_zero_of_notMem hL hA h
    linarith
  obtain ⟨-, hpack, hκ⟩ := occupied_labelCost hP hd ht hL hA hi
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  refine le_of_forall_pos_slack fun δ hδ => ?_
  have htail := dense_labelTail_of_two_le hP hd ht hdvd hL hdense hh hδ
  have hC : 0 ≤ ((h : ℝ) - 2) * labelCostScale t μ lam i + 2 * (t - μ i) + δ :=
    add_nonneg (add_nonneg (mul_nonneg (by linarith) hκ) (by linarith)) hδ.le
  have hrow := shiftedRows_of_labelTail hP hd ht hL hA hb hC htail w hw hsum
  have hmul : ((h : ℝ) - 2) * labelCostScale t μ lam i ≤ ((h : ℝ) - 2) * (t - μ i) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-- **Packing rows of a profile.** At a modulus dividing the least positive members, with fixed
occupied labels and target, the label masses at a cutoff above the scale satisfy the packing
rows. -/
theorem packingRows_of_profile (hP : StandingProfile U S P a) (hd : 0 < d) (ht : 0 ≤ t)
    (hat : a ≤ t) (hdvd : ∀ᶠ n in U, d ∣ leastPositive (S n)) (hL : LabelProfile U S t d μ lam)
    (hA : ∀ᶠ n in U, rowResidues (S n) d ⌊t * n⌋₊ = A) (hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = b) :
    PackingRows d A b t μ := by
  have hzero (r : ZMod d) (hr : r ∉ A) : μ r = 0 := labelMass_eq_zero_of_notMem hL hA hr
  have hle (r : ZMod d) : μ r ≤ t := by
    by_cases hr : r ∈ A
    · have := occupied_labelCost hP hd ht hL hA hr
      linarith
    · rw [hzero r hr]
      exact ht
  refine ⟨labelMass_nonneg hL, hzero, hle, fun w hw hsum => ?_, fun hdense w hw hsum => ?_,
    fun i hdense h hh w hw hsum => ?_⟩
  · have h1 := closure_cost_le hP hd ht hL hA (fun i : Fin w.length => w[i.1])
      (fun i => hw _ (List.getElem_mem i.2)) (by rw [Fin.sum_univ_getElem]; exact hsum)
    have h2 := sum_labelCostScale_le hP hd ht hL hA w hw
    linarith
  · refine le_of_forall_pos_slack fun δ hδ => ?_
    have htail := zero_labelTail hP hd ht hat hdvd hL hdense hδ
    have hrow := shiftedRows_of_labelTail hP hd ht hL hA hb (by linarith [hle 0]) htail w hw
      (by rw [zero_add]; exact hsum)
    linarith
  · exact packingLevRow_of_profile hP hd ht hdvd hL hA hb hdense (h := h) (by omega) w hw hsum

end Profile

end Erdos361
