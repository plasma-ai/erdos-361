module

public import Erdos361.Exact.FinalPairTable
public import Erdos361.Certificates.Row6PairCap.Cover
import all Erdos361.Certificates.Row6PairCap.Cover
import all Erdos361.Certificates.Row6PairCap.Sound
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Receiver inequalities for the final pair cap

Use the verified row loads and strict costs. In the sole remaining
case the receiver inequalities on 1, 2, 4, 5 and four copies of 3
force saturation of the zero label.
-/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Row6PairCap

open Cert6C (Row WeightedRow sum halfSupports eligible exists_branch_of_coverOK)

private theorem receiver_lt {T Q : List ℕ} {lo C : NQ} {rows : List WeightedRow}
    {m : ℕ → ℝ} (h : receiverOK 13 T Q lo C rows = true)
    (hs : receiverStrict lo C Q rows = true)
    (hm : ReceiverRows 13 T Q lo.val C.val m) :
    ∑ r ∈ insert 0 Q.toFinset, m r < (13 : ℝ) * (3 / 28) := by
  by_cases hnil : rows.isEmpty = true
  · simp only [receiverStrict, hnil, ite_true, NQ.lt_iff, NQ.val_nsmul] at hs
    have hcost : ((Q.length + 1 : ℕ) : ℝ) * (NQ.tsub cutoff lo).val < (13 : ℝ) * bound.val := by
      exact_mod_cast hs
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
      _ < _ := (mul_le_mul_of_nonneg_right hc hn).trans_lt hcost
  · have hfalse : rows.isEmpty = false := Bool.eq_false_of_not_eq_true hnil
    simp only [receiverOK, hfalse, Bool.false_eq_true, ite_false, Bool.and_eq_true,
      List.all_eq_true, NQ.le_iff] at h
    simp only [receiverStrict, hfalse, Bool.false_eq_true, ite_false, NQ.lt_iff] at hs
    have hcost : ((sum (fun (r, w) => NQ.mul w (receiverRhs lo C r)) rows).val : ℝ) <
        ((NQ.nsmul 13 bound).val : ℝ) := by exact_mod_cast hs
    rw [cast_sum, NQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast, bound_val] at hcost
    rw [Nat.cast_ofNat] at hcost
    refine lt_of_le_of_lt ?_ hcost
    refine dual_le Row.slots Q rows m (fun p => ((receiverRhs lo C p).val : ℝ)) _ hm.nonneg
      (fun p hp => receiverSlots_mem (h.1.1 p hp))
      (fun p hp => receiverRowOK_sound (h.1.1 p hp) hm) (fun r hr => ?_) ?_
    · have h' : ((NQ.ofNat 1).val : ℝ) ≤
          ((sum (fun (p, w) => NQ.nsmul (p.slots.count r) w) rows).val : ℝ) := by
        exact_mod_cast h.1.2 r hr
      simpa only [NQ.val_ofNat, Nat.cast_one, cast_sum, NQ.val_nsmul, Rat.cast_mul,
        Rat.cast_natCast, Rat.cast_one, mul_comm] using h'
    · simp only [NQ.val_mul, Rat.cast_mul, le_refl]

theorem receiver_full_lt {T Q : Finset ℕ} {m : ℕ → ℝ} (hT : T ∈ halfSupports 13)
    (hQ : Q ⊆ eligible 13 T) (h : ReceiverRows 13 T.toList Q.toList (1 / 25) (149 / 320) m) :
    ∑ r ∈ insert 0 Q, m r < (13 : ℝ) * (3 / 28) := by
  obtain ⟨block, hb, t, q, rows, hmem, ht, hq⟩ :=
    exists_branch_of_coverOK (by decide) (by decide) coverK25 receiverK25_cover hT hQ
  have hrows : ReceiverRows 13 t q (⟨1, 24⟩ : NQ).val (⟨149, 319⟩ : NQ).val m := by
    refine receiverRows_of_toFinset (t := T.toList) (q := Q.toList) (by simpa using ht.symm)
      (by simpa using hq.symm) ?_
    norm_num [NQ.val, NQ.den]
    exact h
  have hblock := List.all_eq_true.mp receiverK25_ok block hb
  have hcost := List.all_eq_true.mp (List.all_eq_true.mp full_strict block hb) (t, q, rows) hmem
  have hok := List.all_eq_true.mp hblock (t, q, rows) hmem
  simpa only [hq] using receiver_lt hok hcost hrows

theorem receiver_short_lt {T Q : Finset ℕ} {m : ℕ → ℝ} (hT : T ∈ halfSupports 13)
    (hQ : Q ⊆ eligible 13 T) (h : ReceiverRows 13 T.toList Q.toList 0 (37 / 84) m)
    (hzero : m 0 ≠ 37 / 84) :
    ∑ r ∈ insert 0 Q, m r < (13 : ℝ) * (3 / 28) := by
  obtain ⟨block, hb, t, q, rows, hmem, ht, hq⟩ :=
    exists_branch_of_coverOK (by decide) (by decide) coverK0 receiverK0_cover hT hQ
  have hrows : ReceiverRows 13 t q (⟨0, 0⟩ : NQ).val (⟨37, 83⟩ : NQ).val m := by
    refine receiverRows_of_toFinset (t := T.toList) (q := Q.toList) (by simpa using ht.symm)
      (by simpa using hq.symm) ?_
    norm_num [NQ.val, NQ.den]
    exact h
  have hblock := List.all_eq_true.mp receiverK0_ok block hb
  have hcost := List.all_eq_true.mp (List.all_eq_true.mp short_or_tie block hb) (t, q, rows) hmem
  have hok := List.all_eq_true.mp hblock (t, q, rows) hmem
  simp only [shortOrTie, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcost
  rcases hcost with hcost | ⟨rfl, rfl⟩
  · simpa only [hq] using receiver_lt hok hcost hrows
  · have h₀ := lt_of_le_of_ne (show m 0 ≤ 37 / 84 by
      simpa only [sub_zero] using h.cap 0 (List.mem_cons_self)) hzero
    have h₁ := hrows.receiver 1 [2, 4, 5] (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have h₃ := hrows.receiver 3 [3, 3, 3] (by decide) (by decide) (by decide) (by decide)
      (by decide)
    rw [← hq]
    norm_num [NQ.val, NQ.den, max_def] at h₁ h₃
    norm_num [Finset.sum_insert, List.toFinset_cons]
    linarith only [h₁, h₃, h₀]

theorem receiver_small_lt {l C : NQ} (hlC : (l, C) ∈ smallClasses) {T Q : Finset ℕ}
    {m : ℕ → ℝ} (hT : T ∈ halfSupports 13) (hQ : Q ⊆ eligible 13 T)
    (h : ReceiverRows 13 T.toList Q.toList l.val C.val m) :
    ∑ r ∈ insert 0 Q, m r < (13 : ℝ) * (3 / 28) := by
  rw [← smallTables_classes] at hlC
  obtain ⟨⟨lC, table⟩, hmem, hfst⟩ := List.mem_map.mp hlC
  obtain rfl : lC = (l, C) := hfst
  have hok := List.all_eq_true.mp smallTables_ok _ hmem
  simp only [tableOK, Bool.and_eq_true] at hok
  obtain ⟨⟨hdom, hcov⟩, hrows⟩ := hok
  obtain ⟨block, hb, t, q, rows, hbr, ht, hq⟩ :=
    exists_branch_of_coverOK (by decide) (by decide) hdom hcov hT hQ
  have hrows' : ReceiverRows 13 t q l.val C.val m :=
    receiverRows_of_toFinset (t := T.toList) (q := Q.toList) (by simpa using ht.symm)
      (by simpa using hq.symm) h
  have hbranch : receiverOK 13 t q l C rows = true :=
    List.all_eq_true.mp (List.all_eq_true.mp hrows block hb) _ hbr
  have hcost := List.all_eq_true.mp small_strict ((l, C), table) hmem
  have hstrict := List.all_eq_true.mp (List.all_eq_true.mp hcost block hb) (t, q, rows) hbr
  simpa only [hq] using receiver_lt hbranch hstrict hrows'

end Erdos361.Certificates.Row6PairCap
