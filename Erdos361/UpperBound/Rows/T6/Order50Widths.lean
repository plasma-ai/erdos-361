module

public import Erdos361.UpperBound.Rows.T6.Order50Cover
public import Erdos361.UpperBound.Anchors.A15.TripledWidths
public import Erdos361.Certificates.T6Order50.Widths

import Erdos361.Certificates.T6Order50.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The physical label widths of the order-50 tripled certificate -/

@[expose] public section

open Filter Topology

namespace Erdos361.T6

open Erdos361.Certificates.T6Order50
open Erdos361.A15

private theorem complement_cast (v : ℕ) : (v : ZMod 50) + (complement v : ZMod 50) = 10 := by
  have hc : ∀ r : Fin 50, (r.val : ZMod 50) + (complement r.val : ZMod 50) = 10 := by decide +kernel
  rw [← ZMod.natCast_mod v 50]
  have h := hc ⟨v % 50, Nat.mod_lt _ (by decide)⟩
  simpa only [complement, Nat.mod_mod] using h

private theorem floor_fold_le {stop : ℝ} (step : ℕ → ℚ) (l : List ℕ) (start : ℚ)
    (hstart : (start : ℝ) ≤ stop) (hsteps : ∀ i ∈ l, (step i : ℝ) ≤ stop) :
    ((l.foldl (fun best i => max best (step i)) start : ℚ) : ℝ) ≤ stop := by
  induction l generalizing start with
  | nil => exact hstart
  | cons i is ih =>
    simp only [List.foldl_cons]
    apply ih
    · rw [Rat.cast_max]
      exact max_le hstart (hsteps i (by simp))
    · exact fun j hj => hsteps j (by simp [hj])

/-- At order 50 the individual bounds in the existing certificate follow
from the three physical tail layers. Here the label set contains exactly the
nonzero labels in the counted prefix. -/
theorem order50_widthsHold_of_tails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {u : ℕ} {E : Finset ℕ} {core : List ℕ}
    (D : DenseMassData U S P a (cutoff : ℝ) 50 u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod 50)) (ha : (minimum : ℝ) ≤ a)
    (hbn : ∀ᶠ n : ℕ in U, (u : ZMod 50) * (n : ZMod 50) = 10)
    (hzero : 0 ∈ sums core core)
    (htail : ∀ r < 50, r ∈ core ∨ r ∈ sums core core ∨ r ∈ sums core (sums core core) →
      ProfileTail U S (u : ZMod 50) (r : ZMod 50)
        (tailHeight core (sums core core) (sums core (sums core core)) r : ℝ)) :
    WidthsHold core (fun r => if r = 0 ∨ r ∈ E then D.mass r else 0) := by
  let C₂ := sums core core
  let C₃ := sums core C₂
  let τ := fun r => tailHeight core C₂ C₃ r
  let exponents := List.range' 1 50
  have hs : (0 : ℝ) ≤ cutoff := by norm_num [cutoff]
  have hmin : (minimum : ℝ) ≤ cutoff := by norm_num [cutoff, minimum]
  have hH (j : ℕ) : (0 : ℝ) ≤ τ j := by
    dsimp [τ, tailHeight]
    split_ifs <;> norm_num [firstHeight]
  have hHit {r k : ℕ} (hr : r ∈ E) {j : ℕ} (hj : j < 50)
      (hres : (k : ZMod 50) * (r : ZMod 50) + (j : ZMod 50) = 10)
      (ht : j ∈ core ∨ j ∈ C₂ ∨ j ∈ C₃) :
      1 - (τ j : ℝ) ≤ k * D.height r := by
    have hres' : (∑ _ : Fin k, (r : ZMod 50)) + j = 10 := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hres
    have hb := first_word_ge_of_tail D hP hu (hH j) (htail j hj ht) hbn (fun _ : Fin k => r)
      (fun _ => hr) hres'
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hb
  intro r hr
  change (if r = 0 ∨ r ∈ E then D.mass r else 0) ≤ (widthCap core C₂ C₃ r : ℝ)
  by_cases h0 : r = 0
  · subst r
    simp only [widthCap, ite_true, true_or]
    rw [Rat.cast_sub]
    exact (D.zero_mass).trans (sub_le_sub_left (le_min ha hmin) _)
  rw [widthCap, ite_eq_right h0]
  simp only [h0, false_or]
  by_cases h₂ : complement r ∈ C₂
  · have h₂' : C₂.contains (complement r) = true := List.contains_iff_mem.mpr h₂
    rw [ite_eq_left h₂', Rat.cast_zero]
    by_cases hm : r ∈ E
    · have hres : (1 : ZMod 50) * (r : ZMod 50) + (complement r : ZMod 50) = 10 := by
        rw [one_mul, complement_cast]
      have h : 1 - (τ (complement r) : ℝ) ≤ D.height r := by
        simpa only [Nat.cast_one, one_mul] using
          hHit (k := 1) (j := complement r) hm (Nat.mod_lt _ (by decide)) hres (Or.inr (Or.inl h₂))
      have hupper : (τ (complement r) : ℝ) + cutoff < 1 := by
        dsimp [τ, tailHeight]
        simp only [h₂', ite_true]
        split_ifs <;> norm_num [firstHeight, cutoff]
      exact False.elim (by linarith only [(D.height_mem r hm).2, h, hupper])
    · rw [ite_eq_right hm]
  · have h₂' : C₂.contains (complement r) = false := Bool.eq_false_iff.mpr fun h => h₂ (List.contains_iff_mem.mp h)
    simp only [h₂', Bool.false_eq_true, ite_false]
    by_cases hm : r ∈ E
    · rw [ite_eq_left hm]
      let F : ℚ := exponents.foldl (fun best k => max best ((1 - τ (complement (k * r))) / k)) minimum
      have hf : (F : ℝ) ≤ D.height r := by
        apply floor_fold_le (fun k => (1 - τ (complement (k * r))) / k) exponents minimum
          (ha.trans (first_height_ge_minimum D hP hm))
        intro k hk
        have hk₀ := (List.mem_range'_1.mp hk).1
        have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
        let j := complement (k * r)
        have hj : j < 50 := Nat.mod_lt _ (by decide)
        rw [Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast, div_le_iff₀ hk']
        by_cases ht : j ∈ core ∨ j ∈ C₂ ∨ j ∈ C₃
        · apply (hHit hm hj ?_ ht).trans_eq (mul_comm _ _)
          rw [← Nat.cast_mul]
          exact complement_cast (k * r)
        · have hnone : τ j = 3 := by
            dsimp [τ, tailHeight]
            have hn := not_or.mp ht
            simp [hn.1, (not_or.mp hn.2).1, (not_or.mp hn.2).2]
          change 1 - (τ j : ℝ) ≤ _
          rw [hnone]
          norm_num
          linarith [mul_nonneg (D.height_mem r hm).1 hk'.le]
      have hpack := (D.packing r hm).trans (sub_le_sub_left hf _)
      unfold eligibleCap
      dsimp only
      change D.mass r ≤ ((max 0 (match exponents.find? (fun k => k * r % 50 == 10) with
        | none => cutoff - F
        | some k => min (cutoff - F) (max (cutoff - 1 / k) (1 / k - F)))) : ℚ)
      split
      · exact hpack.trans (by rw [Rat.cast_max, Rat.cast_sub, Rat.cast_zero]; exact le_max_right _ _)
      · rename_i k hk
        have htest : (k * r % 50 == 10) = true := List.find?_some (p := fun k => k * r % 50 == 10) hk
        have hhit := Nat.eq_of_beq_eq_true htest
        have hk₀ := (List.mem_range'_1.mp (List.mem_of_find?_eq_some hk)).1
        have hk₂ : 2 ≤ k := by
          by_contra! h
          have hk₁ : k = 1 := by omega
          subst k
          rw [one_mul, Nat.mod_eq_of_lt hr] at hhit
          subst r
          exact h₂ (by exact hzero)
        have hhit' : (k : ZMod 50) * (r : ZMod 50) = 10 := by
          rw [← Nat.cast_mul, ← ZMod.natCast_mod, hhit]
          decide
        have hsym := width_le_symmetric D hP hs (by decide : 0 < 50) hk₂ hu hbn hm hf hhit'
        simp only [Rat.cast_max, Rat.cast_min, Rat.cast_sub, Rat.cast_zero, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
        exact le_max_of_le_right (le_min hpack hsym)
    · rw [ite_eq_right hm, eligibleCap, Rat.cast_max, Rat.cast_zero]
      exact le_max_left _ _

end Erdos361.T6
