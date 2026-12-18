/-
Copyright (c) 2026 Matt Palmer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matt Palmer

Modified for Lean v4.36.0. See the accompanying README.
-/
module

public import Vosper.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Arithmetic progressions in `ZMod p`
-/

@[expose] public section

open scoped Pointwise
open Finset

namespace Vosper

variable {p : ℕ}

/-- The arithmetic progression of length `n` in `ZMod p` with first term `a`
and common difference `d`. As a set this is `{a, a+d, ..., a+(n-1)d}`. -/
def apSegment {p : ℕ} (a d : ZMod p) (n : ℕ) : Finset (ZMod p) :=
  (range n).image fun i => a + i • d

/-- The elements of `apSegment a d n` are the terms `a + i • d` with `i < n`. -/
lemma mem_apSegment {a d : ZMod p} {n : ℕ} {x : ZMod p} :
    x ∈ apSegment a d n ↔ ∃ i < n, x = a + i • d := by
  simp [apSegment, eq_comm]

private lemma apSegment_step_zero {a : ZMod p} {n : ℕ} (hn : 0 < n) :
    apSegment a 0 n = {a} := by
  ext x
  simp only [mem_apSegment, mem_singleton, nsmul_zero, add_zero]
  constructor
  · rintro ⟨i, -, rfl⟩
    rfl
  · rintro rfl
    exact ⟨0, hn, by simp⟩

private lemma nsmul_eq_of_lt (hp : p.Prime) {d : ZMod p} (hd : d ≠ 0) {i j : ℕ}
    (hi : i < p) (hj : j < p) (h : i • d = j • d) : i = j := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hmul : (i : ZMod p) * d = (j : ZMod p) * d := by
    simpa [nsmul_eq_mul] using h
  have hcast : (i : ZMod p) = (j : ZMod p) := mul_right_cancel₀ hd hmul
  have hi' : (i : ZMod p).val = i := ZMod.val_natCast_of_lt hi
  have hj' : (j : ZMod p).val = j := ZMod.val_natCast_of_lt hj
  rw [← hi', ← hj']
  exact congrArg ZMod.val hcast

/-- For `d ≠ 0`, the first `n ≤ p` terms of a progression of step `d` are distinct. -/
lemma injOn_apSegment (hp : p.Prime) {a d : ZMod p} (hd : d ≠ 0) {n : ℕ}
    (hn : n ≤ p) : Set.InjOn (fun i : ℕ => a + i • d) (range n) := by
  intro i hi j hj hij
  have hi' : i < p := lt_of_lt_of_le (mem_range.mp hi) hn
  have hj' : j < p := lt_of_lt_of_le (mem_range.mp hj) hn
  exact nsmul_eq_of_lt hp hd hi' hj' (add_left_cancel hij)

/-- For `d ≠ 0` and `n ≤ p`, the progression `apSegment a d n` has `n` elements. -/
lemma card_apSegment (hp : p.Prime) {a d : ZMod p} (hd : d ≠ 0) {n : ℕ}
    (hn : n ≤ p) : #(apSegment a d n) = n := by
  rw [apSegment, card_image_of_injOn (injOn_apSegment hp hd hn), card_range]

/-- Translating a progression by `c` moves its first term by `c`. -/
lemma vadd_apSegment (c a d : ZMod p) (n : ℕ) :
    c +ᵥ apSegment a d n = apSegment (c + a) d n := by
  ext x
  constructor
  · intro hx
    rcases mem_vadd_finset.mp hx with ⟨y, hy, rfl⟩
    rcases mem_apSegment.mp hy with ⟨i, hi, rfl⟩
    refine mem_apSegment.mpr ⟨i, hi, ?_⟩
    simp [vadd_eq_add, add_assoc]
  · intro hx
    rcases mem_apSegment.mp hx with ⟨i, hi, rfl⟩
    refine mem_vadd_finset.mpr ⟨a + i • d, mem_apSegment.mpr ⟨i, hi, rfl⟩, ?_⟩
    simp [vadd_eq_add, add_assoc]

/-- `A` is an arithmetic progression if it equals some `apSegment`. -/
def IsAP (A : Finset (ZMod p)) : Prop :=
  ∃ a d n, A = apSegment a d n

/-- The progression of length two from `0` with step `d` is `{0, d}`. -/
lemma apSegment_two (d : ZMod p) : apSegment 0 d 2 = {0, d} := by
  ext x
  simp only [mem_apSegment, mem_insert, mem_singleton]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · simp
    · simp
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨1, by omega, by simp⟩

/-- Adding `{0, d}` to a progression of step `d` lengthens it by one. -/
lemma apSegment_succ_pair (a d : ZMod p) (n : ℕ) :
    apSegment a d (n + 1) + ({0, d} : Finset (ZMod p)) = apSegment a d (n + 2) := by
  rw [add_pair]
  ext x
  constructor
  · intro hx
    rcases mem_union.mp hx with hx | hx
    · rcases mem_apSegment.mp hx with ⟨i, hi, rfl⟩
      exact mem_apSegment.mpr ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
    · rcases mem_vadd_finset.mp hx with ⟨y, hy, rfl⟩
      rcases mem_apSegment.mp hy with ⟨i, hi, rfl⟩
      refine mem_apSegment.mpr ⟨i + 1, Nat.succ_lt_succ hi, ?_⟩
      calc
        d +ᵥ (a + i • d) = d + (a + i • d) := vadd_eq_add _ _
        _ = a + (d + i • d) := by rw [add_left_comm]
        _ = a + (i • d + d) := by rw [add_comm d]
        _ = a + (i + 1) • d := by rw [add_nsmul, one_nsmul]
  · intro hx
    rcases mem_apSegment.mp hx with ⟨i, hi, rfl⟩
    cases i with
    | zero =>
      exact mem_union_left _ (mem_apSegment.mpr ⟨0, Nat.succ_pos _, by simp⟩)
    | succ i =>
      have hi' : i < n + 1 := Nat.succ_lt_succ_iff.mp hi
      refine mem_union_right _ ?_
      refine mem_vadd_finset.mpr ⟨a + i • d, mem_apSegment.mpr ⟨i, hi', rfl⟩, ?_⟩
      calc
        d +ᵥ (a + i • d) = d + (a + i • d) := vadd_eq_add _ _
        _ = a + (d + i • d) := by rw [add_left_comm]
        _ = a + (i • d + d) := by rw [add_comm d]
        _ = a + (i + 1) • d := by rw [add_nsmul, one_nsmul]

/-- A progression with at least two and fewer than `p` elements has a nonzero step and
length equal to its size. -/
lemma IsAP.obtain_card (hp : p.Prime) {A : Finset (ZMod p)}
    (hA : IsAP A) (hge : 2 ≤ #A) (hsmall : #A < p) :
    ∃ a d, d ≠ 0 ∧ A = apSegment a d #A := by
  have : NeZero p := prime_neZero hp
  rcases hA with ⟨a, d, n, rfl⟩
  have hn : 0 < n := by
    have : 0 < #(apSegment a d n) := lt_of_lt_of_le (by decide : (0 : ℕ) < 2) hge
    exact Nat.pos_of_ne_zero fun h => by simp [apSegment, h] at this
  have hd : d ≠ 0 := by
    intro hd
    have : apSegment a d n = {a} := by simpa [hd] using apSegment_step_zero hn
    simp [this] at hge
  have hn_lt : n < p := by
    by_contra hne
    have hle : p ≤ n := Nat.le_of_not_lt hne
    have hsub : apSegment a d p ⊆ apSegment a d n := by
      intro x hx
      rcases mem_apSegment.mp hx with ⟨i, hi, rfl⟩
      exact mem_apSegment.mpr ⟨i, lt_of_lt_of_le hi hle, rfl⟩
    have hcard : #(apSegment a d p) = p := card_apSegment hp hd le_rfl
    have hp_univ : apSegment a d p = univ :=
      eq_univ_of_card _ (by simpa [card_univ_zmod] using hcard)
    have hn_univ : apSegment a d n = univ :=
      Subset.antisymm (subset_univ _) (by simpa [hp_univ] using hsub)
    have : #(apSegment a d n) = p := by simp [hn_univ]
    exact (lt_irrefl _) (this ▸ hsmall)
  have hn_le : n ≤ p := le_of_lt hn_lt
  have hcard : #(apSegment a d n) = n := card_apSegment hp hd hn_le
  exact ⟨a, d, hd, by rw [hcard]⟩

end Vosper
