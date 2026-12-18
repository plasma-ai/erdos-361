module

public import Erdos361.Certificates.Row6PairCap.Checker
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Soundness of the row 6 receiver and order-nine checkers -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Row6PairCap

open Cert6C (Row WeightedRow wordOK sum complement)

private theorem cutoff_val : (cutoff.val : ℝ) = 37 / 84 := by norm_num [cutoff, NQ.val, NQ.den]

private theorem bound_val : (bound.val : ℝ) = 3 / 28 := by norm_num [bound, NQ.val, NQ.den]

private theorem cast_tsub (a b : NQ) : ((NQ.tsub a b).val : ℝ) = max 0 ((a.val : ℝ) - b.val) := by
  rw [NQ.val_tsub, Rat.cast_max, Rat.cast_sub, Rat.cast_zero, max_comm]

private theorem cast_sum (f : WeightedRow → NQ) (rows : List WeightedRow) :
    ((sum f rows).val : ℝ) = (rows.map fun r => ((f r).val : ℝ)).sum := by
  induction rows with
  | nil => simp [sum, NQ.val_ofNat]
  | cons r rows ih => simp [sum, NQ.val_add, ih]

private theorem cast_nineSum (f : WeightedNineRow → NQ) (rows : List WeightedNineRow) :
    ((nineSum f rows).val : ℝ) = (rows.map fun r => ((f r).val : ℝ)).sum := by
  induction rows with
  | nil => simp [nineSum, NQ.val_ofNat]
  | cons r rows ih => simp [nineSum, NQ.val_add, ih]

private theorem wordOK_spec {Q : List ℕ} {k : ℕ} {w : List ℕ} (h : wordOK Q k w = true) :
    k ≤ w.length ∧ w.length ≤ 8 ∧ (∀ r ∈ w, r ∈ Q) := by
  simp only [wordOK, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- A weighted dual whose rows hold, with load at least one on every label of `0 :: Q`, bounds
the sum of the nonnegative masses of those labels by its cost. -/
private theorem dual_le {ρ : Type} (slots : ρ → List ℕ) (Q : List ℕ) (rows : List (ρ × NQ))
    (m : ℕ → ℝ) (rhs : ρ → ℝ) (budget : ℝ) (hm : ∀ r, 0 ≤ m r)
    (hslots : ∀ p ∈ rows, ∀ r ∈ slots p.1, r ∈ 0 :: Q)
    (hrow : ∀ p ∈ rows, ((slots p.1).map m).sum ≤ rhs p.1)
    (hload : ∀ r ∈ 0 :: Q, 1 ≤ (rows.map fun p => (p.2.val : ℝ) * ((slots p.1).count r : ℝ)).sum)
    (hcost : (rows.map fun p => (p.2.val : ℝ) * rhs p.1).sum ≤ budget) :
    ∑ r ∈ insert 0 Q.toFinset, m r ≤ budget := by
  have hslot (p : ρ × NQ) (hp : p ∈ rows) :
      ∑ r ∈ insert 0 Q.toFinset, ((slots p.1).count r : ℝ) * m r = ((slots p.1).map m).sum := by
    rw [Finset.sum_list_map_count]
    simp only [nsmul_eq_mul]
    symm
    apply Finset.sum_subset
    · intro r hr
      rw [← List.toFinset_cons]
      exact List.mem_toFinset.mpr (hslots p hp r (List.mem_toFinset.mp hr))
    · intro r _ hr
      simp [List.count_eq_zero.mpr (fun hr' => hr (List.mem_toFinset.mpr hr'))]
  have hexchange : ∑ r ∈ insert 0 Q.toFinset,
      (rows.map fun p => (p.2.val : ℝ) * ((slots p.1).count r : ℝ)).sum * m r =
      (rows.map fun p => (p.2.val : ℝ) *
        ∑ r ∈ insert 0 Q.toFinset, ((slots p.1).count r : ℝ) * m r).sum := by
    clear hslot hrow hload hcost hslots
    induction rows with
    | nil => simp
    | cons p rows ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih,
        Finset.mul_sum, mul_assoc]
  calc
    _ ≤ ∑ r ∈ insert 0 Q.toFinset,
        (rows.map fun p => (p.2.val : ℝ) * ((slots p.1).count r : ℝ)).sum * m r :=
      Finset.sum_le_sum fun r hr => by
        rw [← List.toFinset_cons, List.mem_toFinset] at hr
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hload r hr) (hm r)
    _ = (rows.map fun p => (p.2.val : ℝ) *
        ∑ r ∈ insert 0 Q.toFinset, ((slots p.1).count r : ℝ) * m r).sum := hexchange
    _ ≤ (rows.map fun p => (p.2.val : ℝ) * rhs p.1).sum := by
      apply List.sum_le_sum fun p hp => ?_
      rw [hslot p hp]
      exact mul_le_mul_of_nonneg_left (hrow p hp) (by exact_mod_cast p.2.val_nonneg)
    _ ≤ budget := hcost

private theorem receiverSlots_mem {e : ℕ} {T Q : List ℕ} {row : Row}
    (h : receiverRowOK e T Q row = true) : ∀ r ∈ row.slots, r ∈ 0 :: Q := by
  cases row with
  | cap r => simpa [receiverRowOK, Cert6C.rowOK, Cert6C.rowOKAt, Row.slots] using h
  | tail w =>
    simp only [receiverRowOK, Cert6C.rowOK, Cert6C.rowOKAt, Bool.and_eq_true] at h
    have hw := (wordOK_spec h.1).2.2
    exact fun r hr => List.mem_cons_of_mem 0 (hw r hr)
  | deficit w =>
    simp only [receiverRowOK, Cert6C.rowOK, Cert6C.rowOKAt, Bool.and_eq_true] at h
    have hw := (wordOK_spec h.1).2.2
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem 0 (hw r hr)
  | receiver w =>
    cases w with
    | nil => simp [receiverRowOK, Cert6C.rowOK, Cert6C.rowOKAt] at h
    | cons r w =>
      simp only [receiverRowOK, Cert6C.rowOK, Cert6C.rowOKAt, Bool.and_eq_true] at h
      have hw := (wordOK_spec h.1.1).2.2
      exact fun t ht => List.mem_cons_of_mem 0 (hw t ht)
  | denseZero => simp [receiverRowOK] at h

private theorem receiverCap_le {e : ℕ} {T Q : List ℕ} {lo C : NQ} {m : ℕ → ℝ}
    (hm : ReceiverRows e T Q lo.val C.val m) {r : ℕ} (hr : r ∈ 0 :: Q) :
    m r ≤ (NQ.tsub cutoff lo).val := by
  rw [cast_tsub, cutoff_val]
  exact (hm.cap r hr).trans (le_max_right _ _)

private theorem receiverRowOK_sound {e : ℕ} {T Q : List ℕ} {lo C : NQ} {row : Row} {m : ℕ → ℝ}
    (h : receiverRowOK e T Q row = true) (hm : ReceiverRows e T Q lo.val C.val m) :
    (row.slots.map m).sum ≤ (receiverRhs lo C row).val := by
  cases row with
  | cap r =>
    have hr : r ∈ 0 :: Q := by simpa [receiverRowOK, Cert6C.rowOK, Cert6C.rowOKAt] using h
    simpa only [Row.slots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      receiverRhs] using receiverCap_le hm hr
  | tail w =>
    simp only [receiverRowOK, Cert6C.rowOK, Cert6C.rowOKAt, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hmin, hmax, hmem⟩ := wordOK_spec h.1
    refine (hm.tail w hmin hmax hmem h.2).trans ?_
    simp only [receiverRhs, cast_tsub, NQ.val_add, Rat.cast_add, NQ.val_nsmul, Rat.cast_mul,
      Rat.cast_natCast, NQ.val_ofNat, Nat.cast_one, cutoff_val]
    refine le_trans ?_ (le_max_right _ _)
    linarith
  | deficit w =>
    simp only [receiverRowOK, Cert6C.rowOK, Cert6C.rowOKAt, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨hmin, hmax, hmem⟩ := wordOK_spec h.1
    simpa only [Row.slots, List.map_cons, List.sum_cons, receiverRhs, cast_tsub, NQ.val_add,
      Rat.cast_add, NQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast, NQ.val_ofNat,
      Nat.cast_one, Rat.cast_one, cutoff_val] using hm.deficit w hmin hmax hmem h.2
  | receiver w =>
    cases w with
    | nil => simp [receiverRowOK, Cert6C.rowOK, Cert6C.rowOKAt] at h
    | cons r w =>
      simp only [receiverRowOK, Cert6C.rowOK, Cert6C.rowOKAt, Bool.and_eq_true, Nat.beq_eq,
        decide_eq_true_eq] at h
      obtain ⟨hmin, hmax, hmem⟩ := wordOK_spec h.1.1
      have hlength : (1 : ℕ) ≤ (r :: w).length := by omega
      have hcast : (((r :: w).length - 1 : ℕ) : ℝ) = ((r :: w).length : ℝ) - 1 := by
        rw [Nat.cast_sub hlength, Nat.cast_one]
      refine (hm.receiver r w hmin hmax hmem h.1.2 h.2).trans ?_
      simp only [receiverRhs, cast_tsub, NQ.val_add, Rat.cast_add, NQ.val_nsmul, Rat.cast_mul,
        Rat.cast_natCast, NQ.val_ofNat, Nat.cast_one, cutoff_val, hcast, sub_add_eq_sub_sub]
      refine le_trans ?_ (le_max_right _ _)
      linarith
  | denseZero => simp [receiverRowOK] at h

/-- Every checked receiver branch bounds the full sum of its positive labels and label zero. -/
theorem receiverOK_sound {e : ℕ} {T Q : List ℕ} {lo C : NQ} {rows : List WeightedRow}
    {m : ℕ → ℝ} (h : receiverOK e T Q lo C rows = true)
    (hm : ReceiverRows e T Q lo.val C.val m) :
    ∑ r ∈ insert 0 Q.toFinset, m r ≤ (e : ℝ) * (3 / 28) := by
  by_cases hnil : rows.isEmpty = true
  · have hp := h
    simp only [receiverOK, hnil, ite_true, NQ.le_iff, NQ.val_nsmul] at hp
    have hcost : ((Q.length + 1 : ℕ) : ℝ) * (NQ.tsub cutoff lo).val ≤ (e : ℝ) * bound.val := by
      exact_mod_cast hp
    rw [bound_val] at hcost
    have hn : (0 : ℝ) ≤ (NQ.tsub cutoff lo).val := by exact_mod_cast NQ.val_nonneg _
    have hc : ((insert 0 Q.toFinset).card : ℝ) ≤ ((Q.length + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show (insert 0 Q.toFinset).card ≤ Q.length + 1 from by
        rw [← List.toFinset_cons]
        exact List.toFinset_card_le _)
    calc
      _ ≤ ∑ r ∈ insert 0 Q.toFinset, ((NQ.tsub cutoff lo).val : ℝ) :=
        Finset.sum_le_sum fun r hr => by
          rw [← List.toFinset_cons, List.mem_toFinset] at hr
          exact receiverCap_le hm hr
      _ = ((insert 0 Q.toFinset).card : ℝ) * (NQ.tsub cutoff lo).val := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hc hn).trans hcost
  · have hfalse : rows.isEmpty = false := Bool.eq_false_of_not_eq_true hnil
    simp only [receiverOK, hfalse, Bool.false_eq_true, ite_false, Bool.and_eq_true,
      List.all_eq_true, NQ.le_iff] at h
    have hcost : ((sum (fun (r, w) => NQ.mul w (receiverRhs lo C r)) rows).val : ℝ) ≤
        ((NQ.nsmul e bound).val : ℝ) := by exact_mod_cast h.2
    rw [cast_sum, NQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast, bound_val] at hcost
    refine dual_le Row.slots Q rows m (fun p => ((receiverRhs lo C p).val : ℝ)) _ hm.nonneg
      (fun p hp => receiverSlots_mem (h.1.1 p hp))
      (fun p hp => receiverRowOK_sound (h.1.1 p hp) hm) (fun r hr => ?_) ?_
    · have h' : ((NQ.ofNat 1).val : ℝ) ≤
          ((sum (fun (p, w) => NQ.nsmul (p.slots.count r) w) rows).val : ℝ) := by
        exact_mod_cast h.1.2 r hr
      simpa only [NQ.val_ofNat, Nat.cast_one, cast_sum, NQ.val_nsmul, Rat.cast_mul,
        Rat.cast_natCast, Rat.cast_one, mul_comm] using h'
    · simpa only [NQ.val_mul, Rat.cast_mul] using hcost

private theorem nineSlots_mem {T Q : List ℕ} {row : NineRow} (h : nineRowOK T Q row = true) :
    ∀ r ∈ row.slots, r ∈ 0 :: Q := by
  cases row with
  | cap r => simpa [nineRowOK, NineRow.slots] using h
  | tail w =>
    simp only [nineRowOK, Bool.and_eq_true] at h
    have hw := (wordOK_spec h.1).2.2
    exact fun r hr => List.mem_cons_of_mem 0 (hw r hr)
  | deficit w =>
    simp only [nineRowOK, Bool.and_eq_true] at h
    have hw := (wordOK_spec h.1).2.2
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem 0 (hw r hr)

private theorem nineRowOK_sound {T Q : List ℕ} {row : NineRow} {m : ℕ → ℝ}
    (h : nineRowOK T Q row = true) (hm : NineRows T Q m) :
    (row.slots.map m).sum ≤ (nineRhs row).val := by
  cases row with
  | cap r =>
    have hr : r ∈ 0 :: Q := by simpa [nineRowOK] using h
    simp only [NineRow.slots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      nineRhs]
    by_cases hr0 : r = 0
    · subst hr0
      norm_num [NQ.val, NQ.den]
      exact hm.capZero
    · have hQ : r ∈ Q := (List.mem_cons.mp hr).resolve_left hr0
      rw [show Nat.beq r 0 = false from
        Bool.eq_false_of_not_eq_true fun h' => hr0 (Nat.eq_of_beq_eq_true h'), Bool.cond_false,
        cutoff_val]
      exact hm.cap r hQ
  | tail w =>
    simp only [nineRowOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hmin, hmax, hmem⟩ := wordOK_spec h.1
    refine (hm.tail w hmin hmax hmem h.2).trans ?_
    simp only [nineRhs, cast_tsub, NQ.val_add, Rat.cast_add, NQ.val_nsmul, Rat.cast_mul,
      Rat.cast_natCast, NQ.val_ofNat, Nat.cast_one, Rat.cast_one, cutoff_val]
    refine le_trans ?_ (le_max_right _ _)
    by_cases h0 : nineComplement w = 0
    · have hb : Nat.beq (nineComplement w) 0 = true := by rw [h0]; rfl
      rw [ite_eq_left h0, hb, Bool.cond_true]
      norm_num [NQ.val, NQ.den]
      linarith
    · have hb : Nat.beq (nineComplement w) 0 = false :=
        Bool.eq_false_of_not_eq_true fun h' => h0 (Nat.eq_of_beq_eq_true h')
      rw [ite_eq_right h0, hb, Bool.cond_false]
      norm_num [NQ.val, NQ.den]
      linarith
  | deficit w =>
    simp only [nineRowOK, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨hmin, hmax, hmem⟩ := wordOK_spec h.1
    have hd := hm.deficit w hmin hmax hmem h.2
    simp only [NineRow.slots, List.map_cons, List.sum_cons, nineRhs, cast_tsub, NQ.val_add,
      Rat.cast_add, NQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast, NQ.val_ofNat, Nat.cast_one,
      Rat.cast_one, cutoff_val]
    norm_num [NQ.val, NQ.den]
    linarith

/-- Every checked order-nine branch bounds the shifted zero mass and the positive labels by
`6/7`. -/
theorem nineOK_sound {T Q : List ℕ} {rows : List WeightedNineRow} {m : ℕ → ℝ}
    (h : nineOK T Q rows = true) (hm : NineRows T Q m) :
    ∑ r ∈ insert 0 Q.toFinset, m r ≤ 6 / 7 := by
  simp only [nineOK, Bool.and_eq_true, List.all_eq_true, NQ.le_iff] at h
  have hcost : ((nineSum (fun (r, w) => NQ.mul w (nineRhs r)) rows).val : ℝ) ≤
      ((⟨6, 6⟩ : NQ).val : ℝ) := by exact_mod_cast h.2
  rw [cast_nineSum, show ((⟨6, 6⟩ : NQ).val : ℝ) = 6 / 7 by norm_num [NQ.val, NQ.den]] at hcost
  refine dual_le NineRow.slots Q rows m (fun p => ((nineRhs p).val : ℝ)) _ hm.nonneg
    (fun p hp => nineSlots_mem (h.1.1 p hp))
    (fun p hp => nineRowOK_sound (h.1.1 p hp) hm) (fun r hr => ?_) ?_
  · have h' : ((NQ.ofNat 1).val : ℝ) ≤
        ((nineSum (fun (p, w) => NQ.nsmul (p.slots.count r) w) rows).val : ℝ) := by
      exact_mod_cast h.1.2 r hr
    simpa only [NQ.val_ofNat, Nat.cast_one, cast_nineSum, NQ.val_nsmul, Rat.cast_mul,
      Rat.cast_natCast, Rat.cast_one, mul_comm] using h'
  · simpa only [NQ.val_mul, Rat.cast_mul] using hcost

end Erdos361.Certificates.Row6PairCap
