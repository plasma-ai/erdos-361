module

public import Erdos361.Certificates.Row6PairCap.BoundedSound
public import Erdos361.UpperBound.General.OriginalRankReceiver
import Init.Data.List.Scan.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Bounded quotient orders for the row 4 rank cap -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Row4Ranks

open Row6PairCap (Index rankCount repeatsOK pairsOK rankLower charges charges_eq charges_val
  rankLower_val ell_val repeatsOK_sound pairsOK_sound)

/-- All odd orders below 1001 that can miss a multiple of 4620. -/
def indexRange : List ℕ :=
  (List.range' 17 492 2).filter fun e => !Nat.beq (Nat.mod 4620 e) 0

theorem mem_indexRange {e : ℕ} (he₀ : 17 ≤ e) (he₁ : e ≤ 999) (hodd : Odd e)
    (hmiss : ¬ e ∣ 4620) : e ∈ indexRange := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range'.mpr ⟨(e - 17) / 2, by omega, ?_⟩, ?_⟩
  · obtain ⟨k, hk⟩ := hodd
    omega
  · rw [Bool.not_eq_true']
    exact Bool.eq_false_of_not_eq_true fun hb => hmiss (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb))

def boundedCutoff : NQ := ⟨23, 59⟩

def boundedTarget : NQ := ⟨1, 11⟩

/-- Prefix mass checked with the zero, unpaired and paired charges on the right. -/
def prefixOK (lo budget paired : NQ) (ν r : ℕ) (charge : NQ) : Bool :=
  NQ.le (NQ.nsmul (Nat.succ ν) boundedCutoff)
    (NQ.add (NQ.add (NQ.add budget lo) charge) (NQ.nsmul (Nat.sub ν r) paired))

/-- Each unpaired prefix length occurs at at most two candidate sizes. -/
def boundsOK (lo C : NQ) (i : Index) : Bool :=
  let ell := NQ.tsub (NQ.ofNat 1) C
  let paired := rankLower lo ell 2
  let budget := NQ.nsmul i.e boundedTarget
  (charges lo ell i).zipIdx.all fun (charge, r) =>
    let other := Nat.sub (Nat.sub i.q0 r) 1
    Nat.blt i.q0 (Nat.succ (Nat.mul 2 r)) ||
      (prefixOK lo budget paired r r charge &&
        (Nat.blt (rankCount i.e) other || prefixOK lo budget paired other r charge))

def indexOK (lo C : NQ) (i : Index) : Bool :=
  Nat.ble (Nat.succ (rankCount i.e)) i.q0 && Nat.ble i.q0 (Nat.mul 2 (rankCount i.e)) &&
  Nat.beq i.arities.length (rankCount i.e) && NQ.le C (NQ.ofNat 1) &&
  repeatsOK i && pairsOK i && boundsOK lo C i

private theorem cutoff_val : (boundedCutoff.val : ℝ) = 23 / 60 := by
  norm_num [boundedCutoff, NQ.val, NQ.den]

private theorem bound_val : (boundedTarget.val : ℝ) = 1 / 12 := by
  norm_num [boundedTarget, NQ.val, NQ.den]

private theorem boundsOK_sound {lo C : NQ} {i : Index} (h : boundsOK lo C i = true)
    (hq : rankCount i.e + 1 ≤ i.q0) (hlen : i.arities.length = rankCount i.e)
    (hC : C.val ≤ 1) {ν : ℕ} (hν : ν ≤ rankCount i.e) :
    (23 / 60 : ℝ) - lo.val + (∑ j ∈ Finset.Icc 1 (unpairedRankCount ν i.q0),
      ((23 / 60 : ℝ) - max (lo.val : ℝ) ((1 - C.val) / (i.arity j : ℝ)))) +
      ((ν - unpairedRankCount ν i.q0 : ℕ) : ℝ) * ((23 / 60 : ℝ) - max (lo.val : ℝ) ((1 - C.val) / 2))
        ≤ (i.e : ℝ) * (1 / 12) := by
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
  have hline : prefixOK lo (NQ.nsmul i.e boundedTarget) (rankLower lo ell 2) ν r charge = true := by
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
  simp only [prefixOK, NQ.le_iff, charge] at hline
  have hcmp : ((NQ.nsmul (Nat.succ ν) boundedCutoff).val : ℝ) ≤
    ((NQ.add (NQ.add (NQ.add (NQ.nsmul i.e boundedTarget) lo)
      ((charges lo ell i)[r]?.getD (NQ.ofNat 0))) (NQ.nsmul (ν - r) (rankLower lo ell 2))).val : ℝ) := by
    exact_mod_cast hline
  simp only [NQ.val_nsmul, NQ.val_add, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast,
    Nat.cast_succ, cutoff_val, bound_val, charges_val lo ell i hr', rankLower_val,
    show (ell.val : ℝ) = 1 - C.val from ell_val C hC] at hcmp
  change (23 / 60 : ℝ) - lo.val + (∑ j ∈ Finset.Icc 1 r,
    ((23 / 60 : ℝ) - max (lo.val : ℝ) ((1 - C.val) / (i.arity j : ℝ)))) +
    ((ν - r : ℕ) : ℝ) * ((23 / 60 : ℝ) - max (lo.val : ℝ) ((1 - C.val) / 2)) ≤
      (i.e : ℝ) * (1 / 12)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
  simp only [Nat.add_sub_cancel, Nat.cast_sub hr] at hcmp ⊢
  linarith only [hcmp]

/-- A checked finite order provides the actual rank tests and each prefix envelope. -/
theorem indexOK_sound {lo C : NQ} {i : Index} (h : indexOK lo C i = true) (he : 0 < i.e) :
    rankCount i.e + 1 ≤ i.q0 ∧
    (∀ j ∈ Finset.Icc 1 (rankCount i.e), 0 < i.arity j → ClassRepeatRankOK 4620 i.e j (i.arity j)) ∧
    ClassPairedRanksOK 4620 i.e (rankCount i.e) i.q0 ∧
    ∀ ν ≤ rankCount i.e, boundedRankReceiverEnvelope (23 / 60) lo.val C.val i.e ν i.q0 i.arity ≤ 1 / 12 := by
  simp only [indexOK, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, NQ.le_iff,
    NQ.val_ofNat, Nat.cast_one] at h
  obtain ⟨⟨⟨⟨⟨⟨hq, _⟩, hlen⟩, hC⟩, hr⟩, hp⟩, hb⟩ := h
  refine ⟨hq, fun _ hj hk => repeatsOK_sound hr hj hk, pairsOK_sound hp, fun ν hν => ?_⟩
  unfold boundedRankReceiverEnvelope
  apply (div_le_iff₀ (Nat.cast_pos.mpr he)).mpr
  simpa only [mul_comm] using boundsOK_sound hb hq hlen hC hν

end Erdos361.Certificates.Row4Ranks
