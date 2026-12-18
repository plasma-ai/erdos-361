module

public import Erdos361.Certificates.Ranks.Checker
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Soundness of the rank certificates -/

@[expose] public section

namespace Erdos361.Certificates.Ranks

/-- The cost constraints for nonnegative minima of the `m` nonzero residue labels.
These are the single-rank and pair-rank instances of the quotient reaching condition. -/
structure RankCosts (modulus e m : ℕ) (L : ℝ) (z : ℕ → ℝ) : Prop where
  /-- Each minimum has nonnegative cost. -/
  nonneg : ∀ j, 0 ≤ z j
  /-- A rank repeated enough times pays the entire budget. -/
  single : ∀ j, 1 ≤ j → j ≤ m → ∀ h, 0 < h →
    (∀ d, d ∣ e → ¬d ∣ modulus → threshold e d ≤ h * projection e d j) → L ≤ h * z j
  /-- A pair of ranks reaching all quotient thresholds pays the entire budget. -/
  pair : ∀ j k, 1 ≤ j → j ≤ m → 1 ≤ k → k ≤ m →
    (∀ d, d ∣ e → ¬d ∣ modulus → threshold e d ≤ projection e d j + projection e d k) →
    L ≤ z j + z k

/-- The literal threshold is the corresponding arithmetic expression. -/
theorem threshold_eq (e d : ℕ) :
    threshold e d = if d = e then (e + 1) / 2 else (d - 1) / 2 := by
  rw [threshold, cond_beq]
  rfl

private theorem mem_quotients {modulus e d : ℕ} (he : 0 < e) (hd : d ∣ e)
    (hd' : ¬d ∣ modulus) : d ∈ quotients modulus e := by
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd he
  have hle : d ≤ e := Nat.le_of_dvd he hd
  rw [quotients, List.mem_filter]
  refine ⟨List.mem_range'.mpr ⟨d - 1, by omega, by omega⟩, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
  · exact Nat.beq_eq.mpr (Nat.dvd_iff_mod_eq_zero.mp hd)
  · cases h : Nat.beq (Nat.mod modulus d) 0 with
    | false => rfl
    | true => exact (hd' (Nat.dvd_iff_mod_eq_zero.mpr (Nat.beq_eq.mp h))).elim

private theorem val_singleCredit_le {modulus e m j : ℕ} {L : ℝ} {z : ℕ → ℝ}
    (he : 0 < e) (hz : RankCosts modulus e m L z) (h1 : 1 ≤ j) (hm : j ≤ m) :
    L * (singleCredit (quotients modulus e) e j).val ≤ z j := by
  unfold singleCredit
  let h := repeats (quotients modulus e) e j
  change L * (cond (Nat.blt 0 h && singleOK (quotients modulus e) e j h)
    (NQ.ofFrac 1 h) (NQ.ofNat 0)).val ≤ z j
  cases hcheck : Nat.blt 0 h && singleOK (quotients modulus e) e j h with
  | false => simpa [NQ.val_ofNat] using hz.nonneg j
  | true =>
    obtain ⟨hh, hs⟩ := Bool.and_eq_true_iff.mp hcheck
    have hpos : 0 < h := Nat.blt_eq.mp hh
    have hword := hz.single j h1 hm h hpos (fun d hd hd' =>
      Nat.ble_eq.mp (List.all_eq_true.mp hs d (mem_quotients he hd hd')))
    rw [Bool.cond_true, NQ.val_ofFrac 1 hpos]
    push_cast
    have hpos' : (0 : ℝ) < h := by exact_mod_cast hpos
    rw [mul_one_div, div_le_iff₀ hpos', mul_comm]
    exact hword

private theorem val_singleCredits_le {modulus e m left length : ℕ} {L : ℝ} {z : ℕ → ℝ}
    (he : 0 < e) (hz : RankCosts modulus e m L z) (h1 : 1 ≤ left)
    (hm : left + length ≤ m + 1) :
    L * (singleCredits (quotients modulus e) e left length).val ≤
      ∑ j ∈ Finset.Ico left (left + length), z j := by
  induction length generalizing left with
  | zero => simp [singleCredits, NQ.val_ofNat]
  | succ length ih =>
    rw [singleCredits, NQ.val_add, Rat.cast_add, mul_add,
      Finset.sum_eq_sum_Ico_succ_bot (by omega) z]
    exact add_le_add (val_singleCredit_le he hz h1 (by omega))
      (by simpa only [Nat.succ_eq_add_one, Nat.add_right_comm left 1 length, Nat.add_assoc] using
        (ih (left := left + 1) (by omega) (by omega)))

private theorem val_pairCredits_le {modulus e m pairs left length : ℕ} {L : ℝ}
    {z : ℕ → ℝ} {w : NQ} (he : 0 < e) (hz : RankCosts modulus e m L z)
    (h1 : 1 ≤ left) (hm : left + length ≤ m + 1)
    (hw : pairCredits (quotients modulus e) e pairs left length = some w) :
    L * w.val ≤ ∑ j ∈ Finset.Ico left (left + length), z j := by
  have pairSound {j k : ℕ} (hj : 1 ≤ j) (hj' : j ≤ m) (hk : 1 ≤ k) (hk' : k ≤ m)
      (hc : pairOK (quotients modulus e) e j k = true) : L ≤ z j + z k :=
    hz.pair j k hj hj' hk hk' fun d hd hd' =>
      Nat.ble_eq.mp (List.all_eq_true.mp hc d (mem_quotients he hd hd'))
  induction pairs generalizing left length w with
  | zero =>
    simp only [pairCredits, Option.some.injEq] at hw
    subst w
    simpa [NQ.val_ofNat] using
      (Finset.sum_nonneg fun j _ => hz.nonneg j :
        0 ≤ ∑ j ∈ Finset.Ico left (left + length), z j)
  | succ pairs ih =>
    obtain _ | _ | length := length
    · simp [pairCredits] at hw
    · rw [pairCredits] at hw
      cases h : Nat.beq pairs 0 && pairOK (quotients modulus e) e left left with
      | false => simp [h] at hw
      | true =>
        simp only [h, Bool.cond_true, Option.some.injEq] at hw
        subst w
        have hpair := pairSound h1 (by omega) h1 (by omega) (Bool.and_eq_true_iff.mp h).2
        norm_num [NQ.val_ofFrac, Nat.Ico_succ_singleton]
        linarith
    · rw [pairCredits] at hw
      cases h : pairOK (quotients modulus e) e left (left + (length + 1)) with
      | false => simp [h, Nat.succ_eq_add_one, Nat.add_eq] at hw
      | true =>
        cases hi : pairCredits (quotients modulus e) e pairs (left + 1) length with
        | none => simp [Nat.succ_eq_add_one, Nat.add_eq, h, hi] at hw
        | some v =>
          simp only [Nat.succ_eq_add_one, Nat.add_eq, h, Bool.cond_true, hi,
            Option.map_some, Option.some.injEq] at hw
          subst w
          have hpair := pairSound h1 (by omega) (by omega) (by omega) h
          have hsum := ih (left := left + 1) (length := length) (by omega) (by omega) hi
          rw [NQ.val_add, NQ.val_ofNat, Rat.cast_add, Rat.cast_natCast, Nat.cast_one,
            Finset.sum_eq_sum_Ico_succ_bot (by omega) z,
            show left + (length + 1 + 1) = (left + 1 + length) + 1 by omega,
            Finset.sum_Ico_succ_top (by omega) z]
          rw [show left + (length + 1) = left + 1 + length by omega] at hpair
          linarith

/-- The credit of a checked witness is a lower bound for the sum of costs after
multiplication by the budget. -/
theorem credit_sound {modulus e m : ℕ} {L : ℝ} {z : ℕ → ℝ} {w : Witness} {weight : NQ}
    (he : 0 < e) (hz : RankCosts modulus e m L z)
    (hw : credit modulus e m w = some weight) :
    L * weight.val ≤ ∑ j ∈ Finset.Icc 1 m, z j := by
  rw [credit] at hw
  cases h : Nat.ble w.singles m with
  | false => simp [h] at hw
  | true =>
    have hs := Nat.ble_eq.mp h
    cases hp : pairCredits (quotients modulus e) e w.pairs (w.singles + 1) (m - w.singles) with
    | none => simp [h, Nat.succ_eq_add_one, hp] at hw
    | some v =>
      simp only [h, Bool.cond_true, Nat.succ_eq_add_one, Nat.sub_eq, hp,
        Option.map_some, Option.some.injEq] at hw
      subst weight
      have hp' := val_pairCredits_le he hz (by omega) (by omega) hp
      have hs' := val_singleCredits_le (length := w.singles) he hz (left := 1) (by omega) (by omega)
      rw [NQ.val_add, Rat.cast_add, mul_add,
        ← Finset.Ico_add_one_right_eq_Icc,
        ← Finset.sum_Ico_consecutive z (m := 1) (n := w.singles + 1) (by omega) (by omega)]
      exact add_le_add (by simpa only [Nat.add_comm 1 w.singles] using hs')
        (by rwa [show w.singles + 1 + (m - w.singles) = m + 1 by omega] at hp')

/-- A checked numeric comparison holds for the real values. -/
theorem capOK_sound {e m : ℕ} {c L a bound weight : NQ}
    (h : capOK e m c L a bound weight = true) :
    (m + 1 : ℝ) * c.val ≤ e * bound.val + (a.val + L.val * weight.val : ℝ) := by
  have h' := (NQ.le_iff _ _).mp h
  rw [NQ.val_nsmul, NQ.val_add, NQ.val_nsmul, NQ.val_add, NQ.val_mul] at h'
  exact_mod_cast h'

end Erdos361.Certificates.Ranks
