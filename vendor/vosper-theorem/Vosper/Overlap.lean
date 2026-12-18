/-
Copyright (c) 2026 Matt Palmer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matt Palmer

Modified for Lean v4.36.0. See the accompanying README.
-/
module

public import Vosper.AP
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel

/-!
# Sets that nearly equal a translate

If a proper subset of `ZMod p` meets its translate in all but one point, it is
an arithmetic progression with that step.
-/

@[expose] public section

open scoped Pointwise
open Finset

namespace Vosper

variable {p : ℕ}

private lemma card_without_pred {A : Finset (ZMod p)} {d : ZMod p}
    (hover : #(A ∩ (d +ᵥ A)) = #A - 1) (hA : 1 ≤ #A) :
    #(A \ (d +ᵥ A)) = 1 := by
  have hsub : A ∩ (d +ᵥ A) ⊆ A := inter_subset_left
  have : A \ (d +ᵥ A) = A \ (A ∩ (d +ᵥ A)) := by
    ext x
    simp [mem_sdiff]
  rw [this, card_sdiff_of_subset hsub, hover]
  omega

private lemma exists_unique_entrance {A : Finset (ZMod p)} {d : ZMod p}
    (hover : #(A ∩ (d +ᵥ A)) = #A - 1) (hA : 1 ≤ #A) :
    ∃! e, e ∈ A ∧ e - d ∉ A := by
  have h1 : #(A \ (d +ᵥ A)) = 1 := card_without_pred hover hA
  rcases card_eq_one.mp h1 with ⟨e, heq⟩
  refine ⟨e, ?_, ?_⟩
  · have he : e ∈ A \ (d +ᵥ A) := by simp [heq]
    rcases mem_sdiff.mp he with ⟨heA, hnv⟩
    exact ⟨heA, fun h => hnv (mem_vadd_iff.mpr h)⟩
  · intro e' ⟨heA, hpred⟩
    have : e' ∈ A \ (d +ᵥ A) :=
      mem_sdiff.mpr ⟨heA, fun h => hpred (mem_vadd_iff.mp h)⟩
    simpa [heq] using this

private lemma exists_index_outside (hp : p.Prime) {A : Finset (ZMod p)} {e d : ZMod p}
    (hd : d ≠ 0) (hsmall : #A < p) :
    ∃ i < p, e + i • d ∉ A := by
  by_contra h
  push Not at h
  have hsub : (range p).image (fun i => e + i • d) ⊆ A := by
    intro x hx
    rcases mem_image.mp hx with ⟨i, hi, rfl⟩
    exact h i (mem_range.mp hi)
  have hcard : #((range p).image fun i => e + i • d) = p := by
    rw [card_image_of_injOn (injOn_apSegment hp hd le_rfl (a := e)), card_range]
  have hle : #((range p).image fun i => e + i • d) ≤ #A := card_le_card hsub
  omega

private lemma exists_first_gap (hp : p.Prime) {A : Finset (ZMod p)} {e d : ZMod p}
    (hd : d ≠ 0) (hsmall : #A < p) (he : e ∈ A) :
    ∃ k, 0 < k ∧ k ≤ p ∧ e + k • d ∉ A ∧ ∀ i < k, e + i • d ∈ A := by
  obtain ⟨i0, hi0, hi0gap⟩ := exists_index_outside hp hd hsmall (e := e)
  let s := (range p).filter fun i => e + i • d ∉ A
  have hs_ne : s.Nonempty :=
    ⟨i0, mem_filter.mpr ⟨mem_range.mpr hi0, hi0gap⟩⟩
  let k := s.min' hs_ne
  have hk_mem : k ∈ s := min'_mem _ _
  have hk_range : k < p := mem_range.mp (mem_filter.mp hk_mem).1
  have hk_gap : e + k • d ∉ A := (mem_filter.mp hk_mem).2
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
    have : e ∉ A := by simpa [hk0] using hk_gap
    exact this he
  refine ⟨k, hk_pos, le_of_lt hk_range, hk_gap, ?_⟩
  intro i hi
  by_contra hni
  have hi_range : i < p := lt_trans hi hk_range
  have : i ∈ s := mem_filter.mpr ⟨mem_range.mpr hi_range, hni⟩
  exact not_le_of_gt hi (min'_le s i this)

private lemma exists_hit_entrance (hp : p.Prime) {x e d : ZMod p} (hd : d ≠ 0) :
    ∃ n < p, x - n • d = e := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let n := ((x - e) * d⁻¹).val
  refine ⟨n, ZMod.val_lt _, ?_⟩
  have hval : (n : ZMod p) = (x - e) * d⁻¹ := ZMod.natCast_zmod_val _
  calc
    x - n • d = x - (n : ZMod p) * d := by rw [nsmul_eq_mul]
    _ = x - ((x - e) * d⁻¹) * d := by rw [hval]
    _ = x - (x - e) := by rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]
    _ = e := sub_sub_cancel _ _

private lemma exists_min_hit_entrance (hp : p.Prime) {x e d : ZMod p} (hd : d ≠ 0) :
    ∃ n < p, x - n • d = e ∧ ∀ i < n, x - i • d ≠ e := by
  obtain ⟨n0, hn0, hn0eq⟩ := exists_hit_entrance hp (x := x) (e := e) hd
  let s := (range p).filter fun n => x - n • d = e
  have hs_ne : s.Nonempty :=
    ⟨n0, mem_filter.mpr ⟨mem_range.mpr hn0, hn0eq⟩⟩
  let n := s.min' hs_ne
  have hn_mem : n ∈ s := min'_mem _ _
  refine ⟨n, mem_range.mp (mem_filter.mp hn_mem).1, (mem_filter.mp hn_mem).2, ?_⟩
  intro i hi heq
  have hi_range : i < p := lt_trans hi (mem_range.mp (mem_filter.mp hn_mem).1)
  have : i ∈ s := mem_filter.mpr ⟨mem_range.mpr hi_range, heq⟩
  exact not_le_of_gt hi (min'_le s i this)

private lemma sub_succ_nsmul (x d : ZMod p) (j : ℕ) :
    x - (j + 1) • d = (x - j • d) - d := by
  rw [add_nsmul, one_nsmul, sub_add_eq_sub_sub]

private lemma eq_add_nsmul_of_sub {x e d : ZMod p} {n : ℕ} (h : x - n • d = e) :
    x = e + n • d :=
  (eq_sub_iff_add_eq.mp h.symm).symm

private lemma add_nsmul_sub_nsmul (e d : ZMod p) {n k : ℕ} (hkn : k ≤ n) :
    e + n • d - (n - k) • d = e + k • d := by
  have h : n • d = (n - k) • d + k • d := by
    rw [← add_nsmul, Nat.sub_add_cancel hkn]
  rw [h]
  abel

private lemma backward_stays_in {A : Finset (ZMod p)} {x e d : ZMod p} {n : ℕ}
    (hx : x ∈ A)
    (hmin : ∀ i < n, x - i • d ≠ e)
    (huniq : ∀ y, y ∈ A ∧ y - d ∉ A → y = e) :
    ∀ i ≤ n, x - i • d ∈ A := by
  intro i hi
  by_contra hni
  let t := (range (n + 1)).filter fun j => x - j • d ∉ A
  have ht_ne : t.Nonempty :=
    ⟨i, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi), hni⟩⟩
  let j := t.min' ht_ne
  have hj_mem : j ∈ t := min'_mem _ _
  have hj_lt : j < n + 1 := mem_range.mp (mem_filter.mp hj_mem).1
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp hj_lt
  have hj_gap : x - j • d ∉ A := (mem_filter.mp hj_mem).2
  have hj_pos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := Nat.eq_zero_of_not_pos h0
    have : x ∉ A := by simpa [hj0] using hj_gap
    exact this hx
  have hjpred : j - 1 < j := Nat.sub_lt hj_pos (by decide)
  have hprev : x - (j - 1) • d ∈ A := by
    have hj1_lt : j - 1 < n + 1 := lt_trans hjpred hj_lt
    have hnotin : j - 1 ∉ t := fun h => not_le_of_gt hjpred (min'_le t (j - 1) h)
    have : ¬(x - (j - 1) • d ∉ A) := by
      simpa [t, mem_filter, mem_range.mpr hj1_lt] using hnotin
    exact not_not.mp this
  have hent : (x - (j - 1) • d) - d ∉ A := by
    have this : x - j • d = (x - (j - 1) • d) - d := by
      calc
        x - j • d = x - ((j - 1) + 1) • d := by
          rw [Nat.sub_add_cancel hj_pos]
        _ = (x - (j - 1) • d) - d := sub_succ_nsmul _ _ _
    exact this ▸ hj_gap
  have heq : x - (j - 1) • d = e := huniq (x - (j - 1) • d) ⟨hprev, hent⟩
  exact hmin (j - 1) (lt_of_lt_of_le hjpred hj_le) heq

/-- If a set `A` of fewer than `p` elements meets its translate by `d ≠ 0` in all but one
point, then `A` is a progression of step `d` and length `#A`. -/
lemma apSegment_from_maximal_shift_overlap (hp : p.Prime)
    {A : Finset (ZMod p)} {d : ZMod p}
    (hd : d ≠ 0) (hsmall : #A < p)
    (hover : #(A ∩ (d +ᵥ A)) = #A - 1) (hA : 1 ≤ #A) :
    ∃ a, A = apSegment a d #A := by
  obtain ⟨e, ⟨heA, _hepred⟩, huniq⟩ := exists_unique_entrance hover hA
  obtain ⟨k, _hkpos, hkle, hkgap, hpath⟩ := exists_first_gap hp hd hsmall heA
  have hpath_set : apSegment e d k ⊆ A := by
    intro y hy
    rcases mem_apSegment.mp hy with ⟨i, hi, rfl⟩
    exact hpath i hi
  have hdist : #(apSegment e d k) = k := card_apSegment hp hd hkle
  have hsubset : A ⊆ apSegment e d k := by
    intro x hx
    obtain ⟨n, _hnlt, hne, hmin⟩ := exists_min_hit_entrance hp (x := x) (e := e) hd
    have hall : ∀ i ≤ n, x - i • d ∈ A :=
      backward_stays_in hx hmin (fun y hy => huniq y hy)
    have hxed : x = e + n • d := eq_add_nsmul_of_sub hne
    have hn_lt_k : n < k := by
      by_contra hnk
      have hkn : k ≤ n := Nat.le_of_not_lt hnk
      have heq' : e + k • d = x - (n - k) • d := by
        rw [hxed, add_nsmul_sub_nsmul e d hkn]
      have hmem : x - (n - k) • d ∈ A := hall (n - k) (Nat.sub_le n k)
      exact hkgap (heq' ▸ hmem)
    exact mem_apSegment.mpr ⟨n, hn_lt_k, hxed⟩
  have heq : A = apSegment e d k := Subset.antisymm hsubset hpath_set
  exact ⟨e, by rw [heq, hdist]⟩

/-- The `IsAP` form of `apSegment_from_maximal_shift_overlap`. -/
lemma IsAP.of_maximal_shift_overlap (hp : p.Prime) {A : Finset (ZMod p)} {d : ZMod p}
    (hd : d ≠ 0) (hsmall : #A < p)
    (hover : #(A ∩ (d +ᵥ A)) = #A - 1) (hA : 1 ≤ #A) :
    IsAP A := by
  rcases apSegment_from_maximal_shift_overlap hp hd hsmall hover hA with ⟨a, ha⟩
  exact ⟨a, d, #A, ha⟩

end Vosper
