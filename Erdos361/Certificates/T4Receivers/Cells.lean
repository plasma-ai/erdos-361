module

public import Erdos361.Certificates.T4Receivers.CellsSound
public import Erdos361.Certificates.T4Receivers.Cells39
public import Erdos361.Certificates.T4Receivers.Cells51
public import Erdos361.UpperBound.Anchors.Receiver
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! # Receiver comparisons for the listed label pairs -/

@[expose] public section

open scoped BigOperators Pointwise

namespace Erdos361.Certificates.T4Receivers

/-- The checked pair and subdivision inventory at an exceptional order. -/
def pairTrees : ℕ → List (Pair × Tree)
  | 39 => pairTrees39
  | 51 => pairTrees51
  | _ => []

/-- The pair has a checked receiver subdivision. -/
def Listed (e : ℕ) (ab : Pair) : Prop := ab ∈ (pairTrees e).map Prod.fst

/-- The residue labels encoded by a mask. -/
def labels (e : ℕ) [NeZero e] (bits : ℕ) : Finset (ZMod e) :=
  Finset.univ.filter fun r => maskMem bits r.val = true

/-- Arithmetic mask membership agrees with the natural binary digit. -/
theorem maskMem_eq_testBit (bits r : ℕ) : maskMem bits r = bits.testBit r := by
  rw [Bool.eq_iff_iff, maskMem, Nat.beq_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  rfl

/-- A residue belongs to the decoded mask exactly when its bit is set. -/
theorem mem_labels {e : ℕ} [NeZero e] {bits : ℕ} {r : ZMod e} :
    r ∈ labels e bits ↔ maskMem bits r.val = true := by
  simp [labels]

private theorem wordSum_mem {e : ℕ} [NeZero e] {bits : ℕ} {xs : List ℕ}
    (hxs : ∀ x ∈ xs, x < e ∧ maskMem bits x = true) :
    (wordSum xs : ZMod e) ∈ xs.length • labels e bits := by
  induction xs with
  | nil => simp [wordSum]
  | cons x xs ih =>
    obtain ⟨hx, hb⟩ := hxs x (by simp)
    have hm : (x : ZMod e) ∈ labels e bits := by
      rw [mem_labels, ZMod.val_natCast_of_lt hx]
      exact hb
    have hr := ih (fun r hr => hxs r (by simp [hr]))
    simp only [List.length_cons, wordSum, Nat.add_eq, Nat.cast_add, add_nsmul, one_nsmul]
    rw [add_comm (x : ZMod e)]
    exact Finset.add_mem_add hr hm

private theorem onset_bridge {e : ℕ} [NeZero e] (he : e = 39 ∨ e = 51) {ab : Pair}
    {a t u : ℝ} {lam : ZMod e → ℝ}
    (ho : Anchors.ReceiverOnsets e (labels e ab.long) (labels e ab.short) a t u lam) :
    Onsets e ab a t u (fun r => lam (r : ZMod e)) := by
  constructor
  · exact fun r _ => ho.minimum (r : ZMod e)
  · intro r hr hm
    apply ho.short
    rw [mem_labels, ZMod.val_natCast_of_lt hr, hm]
    simp
  · intro r hr hm
    apply ho.long
    rw [mem_labels, ZMod.val_natCast_of_lt hr, hm]
    simp
  · intro r _ h aa bb hw
    simp only [witnessOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq,
      List.all_eq_true] at hw
    have hh : 1 ≤ h := by tauto
    have hh' : h ≤ e := by tauto
    have hpq : 2 ≤ aa.length + bb.length := by simpa only [Nat.add_eq] using
      (show 2 ≤ Nat.add aa.length bb.length by tauto)
    have hpq' : aa.length + bb.length ≤ 13 := by simpa only [Nat.add_eq] using
      (show Nat.add aa.length bb.length ≤ 13 by tauto)
    have ha : (wordSum aa : ZMod e) ∈ aa.length • labels e ab.long := wordSum_mem hw.1.1.2
    have hb : (wordSum bb : ZMod e) ∈ bb.length • labels e ab.short := wordSum_mem hw.1.2
    have ht : (h * r + (wordSum aa + wordSum bb)) % e = 3 := by
      change Nat.mod (Nat.add (Nat.mul h r) (Nat.add (wordSum aa) (wordSum bb))) e = 3
      tauto
    have hcast := congrArg (fun m : ℕ => (m : ZMod e)) ht
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast
    have hword : 3 - h • (r : ZMod e) = (wordSum aa : ZMod e) + (wordSum bb : ZMod e) := by
      rw [nsmul_eq_mul, ← hcast]
      ring
    have htail := ho.tail (r : ZMod e) h aa.length bb.length hh hh' hpq hpq'
      (by rw [hword]; exact Finset.add_mem_add ha hb)
    have hslope : (slopeNum e : ℝ) / 44 = Anchors.receiverSlope e := by
      rcases he with rfl | rfl <;> norm_num [slopeNum, Anchors.receiverSlope]
    rw [hslope]
    unfold Anchors.receiverTail at htail
    linarith only [htail]

private theorem listed_treeOK {e : ℕ} {ab : Pair} {tr : Tree} (he : e = 39 ∨ e = 51)
    (h : (ab, tr) ∈ pairTrees e) : treeOK e ab root tr = true := by
  rcases he with rfl | rfl
  · exact List.all_eq_true.mp pairTrees39_checked (ab, tr) h
  · exact List.all_eq_true.mp pairTrees51_checked (ab, tr) h

private theorem real_margin {e : ℕ} (he : e = 39 ∨ e = 51) :
    real (margin e) = Anchors.receiverMargin e := by
  rcases he with rfl | rfl <;> norm_num [real, margin, Anchors.receiverMargin, NQ.val, NQ.ofFrac, NQ.den]

/-- Each listed pair satisfies the receiver score bound with margin `Anchors.receiverMargin e`. -/
theorem listed_score {e : ℕ} [NeZero e] (he : e = 39 ∨ e = 51) {ab : Pair}
    (hab : Listed e ab) {a s t u : ℝ} {lam : ZMod e → ℝ} (hf : Feasible a t u s)
    (ho : Anchors.ReceiverOnsets e (labels e ab.long) (labels e ab.short) a t u lam) :
    ∑ r, max 0 (s - lam r) ≤ (e : ℝ) * (Anchors.subquarterBenchmark s - Anchors.receiverMargin e) := by
  obtain ⟨⟨ab', tr⟩, hi, heq⟩ := List.mem_map.mp hab
  change ab' = ab at heq
  subst ab'
  have hb := root_sound hf (onset_bridge he ho) (listed_treeOK he hi)
  have hsum : (∑ r ∈ Finset.range e, max (s - lam (r : ZMod e)) 0) =
      ∑ r : ZMod e, max 0 (s - lam r) := by
    exact Finset.sum_nbij' (fun r => (r : ZMod e)) ZMod.val (by simp)
      (fun r _ => Finset.mem_range.mpr r.val_lt)
      (fun _ hr => ZMod.val_natCast_of_lt (Finset.mem_range.mp hr))
      (fun r _ => ZMod.natCast_zmod_val r) (fun _ _ => max_comm _ _)
  rw [hsum, real_margin he] at hb
  exact hb

end Erdos361.Certificates.T4Receivers
