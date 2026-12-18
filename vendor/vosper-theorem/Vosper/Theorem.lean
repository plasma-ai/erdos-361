/-
Copyright (c) 2026 Matt Palmer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matt Palmer

Modified for Lean v4.36.0. See the accompanying README.
-/
module

public import Vosper.AP
import Vosper.OneSided

/-!
# Vosper's theorem

Vosper's theorem: the equality case of Cauchy-Davenport in `ZMod p`.
-/

@[expose] public section

open scoped Pointwise
open Finset

namespace Vosper

variable {p : ℕ}

private lemma translate_sumset_left (c : ZMod p) (A B : Finset (ZMod p)) :
    (c +ᵥ A) + B = c +ᵥ (A + B) := add_vadd_left c A B

private lemma translate_sumset_right (c : ZMod p) (A B : Finset (ZMod p)) :
    A + (c +ᵥ B) = c +ᵥ (A + B) := add_vadd_right c A B

private lemma vadd_vadd_cancel (c : ZMod p) (A : Finset (ZMod p)) :
    c +ᵥ ((-c) +ᵥ A) = A := by
  ext x
  constructor
  · intro hx
    have : x - c ∈ (-c) +ᵥ A := mem_vadd_iff.mp hx
    have : (x - c) - (-c) ∈ A := mem_vadd_iff.mp this
    simpa [sub_neg_eq_add, sub_add_cancel] using this
  · intro hx
    refine mem_vadd_iff.mpr ?_
    refine mem_vadd_iff.mpr ?_
    simpa [sub_neg_eq_add, sub_add_cancel]

private lemma card_translate_sumset_right (c : ZMod p) (A B : Finset (ZMod p)) :
    #(A + (c +ᵥ B)) = #(A + B) := by
  rw [translate_sumset_right, card_vadd]

private lemma card_translate_sumset_left (c : ZMod p) (A B : Finset (ZMod p)) :
    #((c +ᵥ A) + B) = #(A + B) := by
  rw [translate_sumset_left, card_vadd]

/-- **Vosper's theorem** (1956). Equality case of Cauchy-Davenport in `ZMod p`.

Let `p` be prime and let `A`, `B` be nonempty subsets of `ZMod p` with `#A ≥ 2`
and `#B ≥ 2`. If `#(A + B) = #A + #B - 1` and the sumset is not almost the
whole field (`#(A + B) ≤ p - 2`), then `A` and `B` are arithmetic progressions
with the same nonzero common difference.

This is the essential inverse statement of Vosper, *The Critical Pairs of
Subsets of a Group of Prime Order*, J. London Math. Soc. **31** (1956),
200–205, doi:10.1112/jlms/s1-31.2.200. The size bound `#(A + B) + 2 ≤ p` is
the textbook form of `|A+B| ≤ p-2`. -/
theorem vosper (hp : p.Prime) {A B : Finset (ZMod p)}
    (hA : 2 ≤ #A) (hB : 2 ≤ #B)
    (heq : #(A + B) = #A + #B - 1)
    (hsmall : #(A + B) + 2 ≤ p) :
    ∃ a b d : ZMod p, d ≠ 0 ∧ A = apSegment a d #A ∧ B = apSegment b d #B := by
  have hBne : B.Nonempty := nonempty_of_two_le hB
  rcases hBne with ⟨b, hb⟩
  have h0 : (0 : ZMod p) ∈ (-b) +ᵥ B := mem_vadd_iff.mpr (by simpa using hb)
  have hB' : 2 ≤ #((-b) +ᵥ B) := by simpa [card_vadd] using hB
  have heq' : #(A + ((-b) +ᵥ B)) = #A + #((-b) +ᵥ B) - 1 := by
    rw [card_translate_sumset_right, card_vadd, heq]
  have hsmall' : #(A + ((-b) +ᵥ B)) + 2 ≤ p := by
    rw [card_translate_sumset_right]
    exact hsmall
  have hAap : IsAP A :=
    vosper_progression_left_zero hp h0 hB' hsmall' heq'
  have hA_lt : #A < p := by
    have := card_le_card (subset_add_of_mem_zero (A := A) h0)
    omega
  rcases hAap.obtain_card hp hA hA_lt with ⟨a, d, hd, hAeq⟩
  set A1 := (-a) +ᵥ A
  have hA1 : A1 = apSegment 0 d #A := by
    have htrans : (-a) +ᵥ A = (-a) +ᵥ apSegment a d #A :=
      congrArg ((-a) +ᵥ ·) hAeq
    calc
      A1 = (-a) +ᵥ A := rfl
      _ = (-a) +ᵥ apSegment a d #A := htrans
      _ = apSegment (-a + a) d #A := vadd_apSegment _ _ _ _
      _ = apSegment 0 d #A := by simp
  have heq1 : #(A1 + ((-b) +ᵥ B)) = #A + #B - 1 := by
    rw [card_translate_sumset_left, card_translate_sumset_right, heq]
  have hsmall1 : #(A1 + ((-b) +ᵥ B)) + 2 ≤ p := by
    rw [card_translate_sumset_left, card_translate_sumset_right]
    exact hsmall
  have hcomm : ((-b) +ᵥ B) + A1 = A1 + ((-b) +ᵥ B) := add_comm _ _
  have hswap_eq : #(((-b) +ᵥ B) + apSegment 0 d #A) = #((-b) +ᵥ B) + #A - 1 := by
    rw [← hA1, hcomm, heq1, card_vadd]
    omega
  have hswap_small : #(((-b) +ᵥ B) + apSegment 0 d #A) + 2 ≤ p := by
    rw [← hA1, hcomm]
    exact hsmall1
  rcases vosper_left_with_right_ap_zero (A := (-b) +ᵥ B) (d := d) (n := #A)
      hp hB' hd hA hswap_small hswap_eq with ⟨b1, hBeq⟩
  refine ⟨a, b + b1, d, hd, hAeq, ?_⟩
  have hform : B = apSegment (b + b1) d #((-b) +ᵥ B) := by
    have hL : B = b +ᵥ ((-b) +ᵥ B) := (vadd_vadd_cancel b B).symm
    calc
      B = b +ᵥ ((-b) +ᵥ B) := hL
      _ = b +ᵥ apSegment b1 d #((-b) +ᵥ B) := congrArg (b +ᵥ ·) hBeq
      _ = apSegment (b + b1) d #((-b) +ᵥ B) := vadd_apSegment _ _ _ _
  exact hform.trans (by rw [card_vadd])

end Vosper
