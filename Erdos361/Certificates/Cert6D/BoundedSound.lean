module

public import Erdos361.Certificates.Cert6D.Bounded
public import Erdos361.UpperBound.General.RankChoices
import Init.Data.List.Scan.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Soundness of the bounded-order rank certificate -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Cert6D

/-- Every order in the bounded range is present in its index list. -/
theorem mem_indexRange {e : ℕ} (he₀ : 17 ≤ e) (he₁ : e ≤ 199) (hodd : Odd e)
    (hmiss : ¬ e ∣ 105) : e ∈ indexRange := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range'.mpr ⟨(e - 17) / 2, by omega, ?_⟩, ?_⟩
  · obtain ⟨k, hk⟩ := hodd
    omega
  · rw [Bool.not_eq_true']
    exact Bool.eq_false_of_not_eq_true fun hb => hmiss (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb))

/-- The checked divisor list includes all divisors relevant to the rank theorems. -/
private theorem mem_divisors {e d : ℕ} (hd : d ∈ classRankTestDivisors 105 e) : d ∈ divisors e := by
  obtain ⟨hmem, hde, hmiss⟩ := Finset.mem_filter.mp hd
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hmem
  apply List.mem_filter.mpr
  refine ⟨List.mem_range'_1.mpr ⟨hlo, ?_⟩, ?_⟩
  · change d < 2 + (e - 1)
    omega
  · rw [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true']
    exact ⟨Nat.mod_eq_zero_of_dvd hde,
      Bool.eq_false_of_not_eq_true fun hb => hmiss (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb))⟩

private theorem height_eq (e d : ℕ) : height e d = halfSupportRank e d := by
  by_cases h : d = e <;> simp [height, halfSupportRank, h] <;> rfl

private theorem repeatsOK_sound {i : Index} (h : repeatsOK i = true) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 (rankCount i.e)) (hk : 0 < i.arity j) :
    ClassRepeatRankOK 105 i.e j (i.arity j) := by
  have hj' := Finset.mem_Icc.mp hj
  have hstep : (j - 1).succ = j := by omega
  have hmem : j - 1 ∈ List.range (rankCount i.e) := List.mem_range.mpr (by omega)
  have hrow := List.all_eq_true.mp h (j - 1) hmem
  simp only [hstep, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hrow
  rcases hrow with hzero | ⟨_, hcheck⟩
  · omega
  · intro d hd
    change halfSupportRank i.e d ≤ Nat.mul (i.arity j) (Nat.div (Nat.mul j d) i.e)
    simpa only [height_eq, Nat.ble_eq] using hcheck d (mem_divisors hd)

private theorem pairsOK_sound {i : Index} (h : pairsOK i = true) :
    ClassPairedRanksOK 105 i.e (rankCount i.e) i.q0 := by
  intro j hj j' hj' hsum d hd
  have hj₁ := Finset.mem_Icc.mp hj
  have hj₂ := Finset.mem_Icc.mp hj'
  have hstep : (j - 1).succ = j := by omega
  have hother : i.q0 - j = j' := by omega
  have hrow := List.all_eq_true.mp h (j - 1) (List.mem_range.mpr (by omega))
  simp only [hstep, Nat.sub_eq, hother, Bool.or_eq_true, Nat.blt_eq, List.all_eq_true] at hrow
  rcases hrow with hbad | hcheck
  · omega
  · change halfSupportRank i.e d ≤ Nat.add (Nat.div (Nat.mul j d) i.e) (Nat.div (Nat.mul j' d) i.e)
    simpa only [height_eq, Nat.ble_eq] using
      hcheck d (mem_divisors hd)

private theorem rankLower_val (lo ell : NQ) (k : ℕ) :
    ((rankLower lo ell k).val : ℝ) = max (lo.val : ℝ) ((ell.val : ℝ) / k) := by
  rw [rankLower, NQ.val_max, NQ.val_divNat, Rat.cast_max, Rat.cast_div, Rat.cast_natCast]

private theorem charges_eq (lo ell : NQ) (i : Index) :
    charges lo ell i = i.arities.scanl (fun acc k => NQ.add acc (rankLower lo ell k)) (NQ.ofNat 0) := by
  have hscan (ks : List ℕ) (total : NQ) :
      scanCharges lo ell ks total = ks.scanl (fun acc k => NQ.add acc (rankLower lo ell k)) total := by
    induction ks generalizing total with
    | nil => simp [scanCharges]
    | cons k ks ih => simp [scanCharges, ih]
  exact hscan _ _

private theorem charges_step (lo ell : NQ) (i : Index) {m : ℕ} (hm : m + 1 ≤ i.arities.length) :
    ((charges lo ell i)[m + 1]?.getD (NQ.ofNat 0)) =
      NQ.add ((charges lo ell i)[m]?.getD (NQ.ofNat 0)) (rankLower lo ell (i.arity (m + 1))) := by
  have hget : m < i.arities.length := by omega
  have hprev : m < (charges lo ell i).length := by simp [charges_eq]; omega
  have hfirst := getElem?_pos (charges lo ell i) m hprev
  have hnext := getElem?_pos i.arities m hget
  simp only [charges_eq] at hfirst
  simp only [charges_eq, List.getElem?_succ_scanl, Index.arity, Nat.add_sub_cancel,
    hfirst, hnext, Option.bind_some, Option.map_some, Option.getD_some]

private theorem charges_val (lo ell : NQ) (i : Index) {r : ℕ} (hr : r ≤ i.arities.length) :
    (((charges lo ell i)[r]?.getD (NQ.ofNat 0)).val : ℝ) =
      ∑ j ∈ Finset.Icc 1 r, max (lo.val : ℝ) ((ell.val : ℝ) / (i.arity j : ℝ)) := by
  induction r with
  | zero => simp [charges_eq, NQ.val_ofNat]
  | succ r ih =>
    rw [charges_step lo ell i hr, NQ.val_add, Rat.cast_add, ih (by omega), rankLower_val,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1)]

private theorem ell_val (C : NQ) (hC : C.val ≤ 1) :
    ((NQ.tsub (NQ.ofNat 1) C).val : ℝ) = 1 - C.val := by
  rw [NQ.val_tsub, NQ.val_ofNat, Nat.cast_one, max_eq_left (sub_nonneg.mpr hC), Rat.cast_sub, Rat.cast_one]

private theorem boundedCutoff_val : (boundedCutoff.val : ℝ) = 11 / 26 := by
  norm_num [boundedCutoff, NQ.val, NQ.den]

private theorem boundedTarget_val : (boundedTarget.val : ℝ) = 37 / 364 := by
  norm_num [boundedTarget, NQ.val, NQ.den]

private theorem boundsOKAt_sound {cutoff target lo C : NQ} {i : Index}
    (h : boundsOKAt cutoff target lo C i = true)
    (hq : rankCount i.e + 1 ≤ i.q0) (hlen : i.arities.length = rankCount i.e)
    (hC : C.val ≤ 1) {ν : ℕ} (hν : ν ≤ rankCount i.e) :
    (cutoff.val : ℝ) - lo.val + (∑ j ∈ Finset.Icc 1 (unpairedRankCount ν i.q0),
      ((cutoff.val : ℝ) - max (lo.val : ℝ) ((1 - C.val) / (i.arity j : ℝ)))) +
      ((ν - unpairedRankCount ν i.q0 : ℕ) : ℝ) * ((cutoff.val : ℝ) - max (lo.val : ℝ) ((1 - C.val) / 2))
        ≤ (i.e : ℝ) * (target.val : ℝ) := by
  let r := unpairedRankCount ν i.q0
  have hr : r ≤ ν := min_le_left _ _
  have hr' : r ≤ i.arities.length := hlen ▸ hr.trans hν
  let ell := NQ.tsub (NQ.ofNat 1) C
  let charge := (charges lo ell i)[r]?.getD (NQ.ofNat 0)
  have hrlen : r < (charges lo ell i).length := by simp only [charges_eq, List.length_scanl]; omega
  have hmem : (charge, r) ∈ (charges lo ell i).zipIdx := by
    apply List.mem_zipIdx_iff_getElem?.mpr
    dsimp only [charge]
    rw [getElem?_pos (charges lo ell i) r hrlen, Option.getD_some]
  have hrow := List.all_eq_true.mp h (charge, r) hmem
  have hqν : ν + 1 ≤ i.q0 := by omega
  have hrq : r ≤ i.q0 - ν - 1 := min_le_right _ _
  have hline : prefixOKAt cutoff lo (NQ.nsmul i.e target) (rankLower lo ell 2) ν r charge = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.mul_eq, Nat.sub_eq] at hrow
    rcases hrow with hbad | ⟨hone, hother⟩
    · omega
    by_cases heq : r = ν
    · exact heq ▸ hone
    have hmin : r = i.q0 - ν - 1 := by
      by_contra hne
      have : ν ≤ i.q0 - ν - 1 := by
        by_contra! hlt
        exact hne (min_eq_right hlt.le)
      exact heq (min_eq_left this)
    have hotherEq : i.q0 - r - 1 = ν := by omega
    rcases hother with hbad | hgood
    · omega
    · simpa only [hotherEq] using hgood
  simp only [prefixOKAt, NQ.le_iff, charge] at hline
  have hcmp : ((NQ.nsmul (Nat.succ ν) cutoff).val : ℝ) ≤
    ((NQ.add (NQ.add (NQ.add (NQ.nsmul i.e target) lo)
      ((charges lo ell i)[r]?.getD (NQ.ofNat 0))) (NQ.nsmul (ν - r) (rankLower lo ell 2))).val : ℝ) := by
    exact_mod_cast hline
  simp only [NQ.val_nsmul, NQ.val_add, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast,
    Nat.cast_succ, charges_val lo ell i hr', rankLower_val,
    show (ell.val : ℝ) = 1 - C.val from ell_val C hC] at hcmp
  change (cutoff.val : ℝ) - lo.val + (∑ j ∈ Finset.Icc 1 r,
    ((cutoff.val : ℝ) - max (lo.val : ℝ) ((1 - C.val) / (i.arity j : ℝ)))) +
    ((ν - r : ℕ) : ℝ) * ((cutoff.val : ℝ) - max (lo.val : ℝ) ((1 - C.val) / 2)) ≤
      (i.e : ℝ) * (target.val : ℝ)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
  simp only [Nat.add_sub_cancel, Nat.cast_sub hr] at hcmp ⊢
  linarith only [hcmp]

/-- A checked index supplies the repeat and pair conditions and its exact bound for every prefix. -/
structure IndexValid (lo C : ℝ) (i : Index) : Prop where
  pairLower : rankCount i.e + 1 ≤ i.q0
  repeatOK : ∀ j ∈ Finset.Icc 1 (rankCount i.e), 0 < i.arity j →
    ClassRepeatRankOK 105 i.e j (i.arity j)
  pairOK : ClassPairedRanksOK 105 i.e (rankCount i.e) i.q0
  ceiling : ∀ ν ≤ rankCount i.e,
    (11 / 26 : ℝ) - lo + (∑ j ∈ Finset.Icc 1 (unpairedRankCount ν i.q0),
      ((11 / 26 : ℝ) - max lo ((1 - C) / (i.arity j : ℝ)))) +
      ((ν - unpairedRankCount ν i.q0 : ℕ) : ℝ) * ((11 / 26 : ℝ) - max lo ((1 - C) / 2))
        ≤ (i.e : ℝ) * (37 / 364)

/-- The kernel arithmetic test implies the real-valued bounded-order certificate. -/
theorem indexOK_sound {lo C : NQ} {i : Index} (h : indexOK lo C i = true) :
    IndexValid lo.val C.val i := by
  simp only [indexOK, indexOKAt, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, NQ.le_iff,
    NQ.val_ofNat, Nat.cast_one] at h
  obtain ⟨⟨⟨⟨⟨⟨hq, _⟩, hlen⟩, hC⟩, hr⟩, hp⟩, hb⟩ := h
  exact ⟨hq, fun _ hj hk => repeatsOK_sound hr hj hk, pairsOK_sound hp,
    fun _ hν => by
      simpa only [boundedCutoff_val, boundedTarget_val] using boundsOKAt_sound hb hq hlen hC hν⟩

/-- The checked rank conditions and prefix bound at a supplied cutoff and target. -/
theorem indexOKAt_sound {cutoff target lo C : NQ} {i : Index}
    (h : indexOKAt cutoff target lo C i = true) :
    rankCount i.e + 1 ≤ i.q0 ∧
    (∀ j ∈ Finset.Icc 1 (rankCount i.e), 0 < i.arity j → ClassRepeatRankOK 105 i.e j (i.arity j)) ∧
    ClassPairedRanksOK 105 i.e (rankCount i.e) i.q0 ∧
    ∀ ν ≤ rankCount i.e,
      (cutoff.val : ℝ) - lo.val + (∑ j ∈ Finset.Icc 1 (unpairedRankCount ν i.q0),
        ((cutoff.val : ℝ) - max (lo.val : ℝ) ((1 - C.val) / (i.arity j : ℝ)))) +
        ((ν - unpairedRankCount ν i.q0 : ℕ) : ℝ) *
          ((cutoff.val : ℝ) - max (lo.val : ℝ) ((1 - C.val) / 2)) ≤ (i.e : ℝ) * target.val := by
  simp only [indexOKAt, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, NQ.le_iff,
    NQ.val_ofNat, Nat.cast_one] at h
  obtain ⟨⟨⟨⟨⟨⟨hq, _⟩, hlen⟩, hC⟩, hr⟩, hp⟩, hb⟩ := h
  exact ⟨hq, fun _ hj hk => repeatsOK_sound hr hj hk, pairsOK_sound hp,
    fun _ hν => boundsOKAt_sound hb hq hlen hC hν⟩

end Erdos361.Certificates.Cert6D
