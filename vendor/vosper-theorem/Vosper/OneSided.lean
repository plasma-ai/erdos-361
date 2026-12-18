/-
Copyright (c) 2026 Matt Palmer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matt Palmer

Modified for Lean v4.36.0. See the accompanying README.
-/
module

public import Vosper.AP
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Vosper.Overlap
import Vosper.Transform

/-!
# One-sided Vosper

One-sided Vosper: if `0 ∈ B` and `(A, B)` is a nontrivial critical pair, then
`A` is an arithmetic progression. The argument is induction on `#B` via
Davenport transforms.
-/

@[expose] public section

open scoped Pointwise
open Finset

namespace Vosper

variable {p : ℕ}

/-- If `0 ∈ B`, then `A ⊆ A + B`. -/
lemma subset_add_of_mem_zero {A B : Finset (ZMod p)} (h0 : (0 : ZMod p) ∈ B) :
    A ⊆ A + B := by
  intro a ha
  exact mem_add.mpr ⟨a, ha, 0, h0, add_zero a⟩

private lemma card_pair_of_ne {d : ZMod p} (hd : d ≠ 0) :
    #({0, d} : Finset (ZMod p)) = 2 := by
  rw [card_insert_of_notMem (by
    simp only [mem_singleton]
    exact Ne.symm hd), card_singleton]

private lemma eq_sub_of_add_eq {a δ e r : ZMod p} (h : a + δ = e - r) :
    e - δ = a + r := by
  have hsum : a + δ + r = e := by
    have := congrArg (fun z => z + r) h
    simpa [sub_add_cancel] using this
  rw [add_right_comm] at hsum
  exact (eq_sub_iff_add_eq.mpr hsum).symm

private lemma eq_add_of_vadd_neg {x e b : ZMod p} (h : x = e + -b) :
    e = x + b := by
  rw [h, add_assoc, neg_add_cancel, add_zero]

private lemma nonempty_of_critical {A B : Finset (ZMod p)}
    (hB : 2 ≤ #B) (heq : #(A + B) = #A + #B - 1) : A.Nonempty := by
  by_contra hA
  have hAempty : A = ∅ := not_nonempty_iff_eq_empty.mp hA
  have hsum : A + B = ∅ := by simp [hAempty]
  simp [hAempty] at heq
  omega

private lemma card_add_zero {A B : Finset (ZMod p)} (h0 : (0 : ZMod p) ∈ B)
    (hA : A.Nonempty) : (A + B).Nonempty := by
  rcases hA with ⟨a, ha⟩
  exact ⟨a, mem_add.mpr ⟨a, ha, 0, h0, add_zero a⟩⟩

private lemma two_le_davenport_excess {S T B : Finset (ZMod p)}
    (hSsub : S ⊆ T) (hTle : #T ≤ p)
    (hTlb : min p (#S + #B - 1) ≤ #T)
    (hBgt : 2 < #B) (hSsmall : #S + 2 ≤ p) :
    2 ≤ #(T \ S) := by
  have hEcard : #(T \ S) = #T - #S := card_sdiff_of_subset hSsub
  cases le_total p (#S + #B - 1) with
  | inl hge =>
    have hpT : p ≤ #T := by
      have : min p (#S + #B - 1) = p := min_eq_left hge
      simpa [this] using hTlb
    have : #T = p := le_antisymm hTle hpT
    omega
  | inr hle =>
    have : #S + #B - 1 ≤ #T := by
      have : min p (#S + #B - 1) = #S + #B - 1 := min_eq_right hle
      simpa [this] using hTlb
    omega

private lemma davenport_disjoint {A B : Finset (ZMod p)} {e : ZMod p} :
    Disjoint (A + davenportTransform A B e)
      ((davenportRemainder A B e).image fun b => e - b) := by
  refine disjoint_left.mpr ?_
  intro x hxL hxR
  rcases mem_add.mp hxL with ⟨a, ha, δ, hδ, rfl⟩
  rcases mem_image.mp hxR with ⟨b, hbR, hxb⟩
  have hxd : a + δ = e - b := hxb.symm
  have hδe : e - δ = a + b := eq_sub_of_add_eq hxd
  have har : a + b ∈ A + B :=
    mem_add.mpr ⟨a, ha, b, (mem_davenportRemainder.mp hbR).1, rfl⟩
  refine (mem_davenportTransform.mp hδ).2 ?_
  rw [hδe]
  exact har

private lemma davenport_left_subset {A B : Finset (ZMod p)} {e : ZMod p} :
    A + davenportTransform A B e ⊆ A + B := by
  intro x hx
  rcases mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
  exact mem_add.mpr ⟨a, ha, b, davenportTransform_subset A B e hb, rfl⟩

private lemma davenport_right_subset {A B : Finset (ZMod p)} {e : ZMod p} :
    (davenportRemainder A B e).image (fun b => e - b) ⊆ A + B := by
  intro x hx
  rcases mem_image.mp hx with ⟨b, hb, rfl⟩
  exact (mem_davenportRemainder.mp hb).2

/-- The Davenport transform of a critical pair at a point of `(A+B)+B \ (A+B)`
is either `{0}` or yields a strictly smaller critical pair on the right. -/
private lemma davenport_critical (hp : p.Prime) {A B : Finset (ZMod p)} {e : ZMod p}
    (h0 : (0 : ZMod p) ∈ B) (hAne : A.Nonempty)
    (hsmall : #(A + B) + 2 ≤ p) (heq : #(A + B) = #A + #B - 1)
    (heE : e ∈ ((A + B) + B) \ (A + B)) :
    davenportTransform A B e = {0} ∨
      (2 ≤ #(davenportTransform A B e) ∧
        #(davenportTransform A B e) < #B ∧
        #(A + davenportTransform A B e) + 2 ≤ p ∧
        #(A + davenportTransform A B e) = #A + #(davenportTransform A B e) - 1) := by
  set D := davenportTransform A B e
  set R := davenportRemainder A B e
  have heS : e ∉ A + B := (mem_sdiff.mp heE).2
  have h0D : (0 : ZMod p) ∈ D :=
    mem_davenportTransform.mpr ⟨h0, by simpa using heS⟩
  have hRne : R.Nonempty := by
    have heT : e ∈ (A + B) + B := (mem_sdiff.mp heE).1
    rcases mem_add.mp heT with ⟨s, hs, b, hb, rfl⟩
    exact ⟨b, mem_davenportRemainder.mpr ⟨hb, by simpa using hs⟩⟩
  have hsplit : #D + #R = #B := card_davenport_add A B e
  have hRpos : 0 < #R := card_pos.mpr hRne
  have hDlt : #D < #B := by omega
  have hleft : A + D ⊆ A + B := davenport_left_subset
  have hright : R.image (fun b => e - b) ⊆ A + B := davenport_right_subset
  have hdisj : Disjoint (A + D) (R.image fun b => e - b) := davenport_disjoint
  have hSlb : #(A + D) + #R ≤ #(A + B) := by
    have hunion : A + D ∪ R.image (fun b => e - b) ⊆ A + B :=
      union_subset hleft hright
    have hucard : #(A + D ∪ R.image (fun b => e - b)) = #(A + D) + #R := by
      rw [card_union_of_disjoint hdisj, card_sub_const]
    have := card_le_card hunion
    omega
  have hDne : D.Nonempty := ⟨0, h0D⟩
  have hDsmall : #(A + D) < p :=
    lt_of_le_of_lt (card_le_card hleft) (by omega)
  have hDeq : #(A + D) = #A + #D - 1 := by
    have hcd := ZMod.cauchy_davenport hp hAne hDne
    have hsumlt : #A + #D - 1 < p := by
      by_contra hge
      have : min p (#A + #D - 1) = p := min_eq_left (Nat.le_of_not_lt hge)
      have : p ≤ #(A + D) := by simpa [this] using hcd
      exact not_lt_of_ge this hDsmall
    have : min p (#A + #D - 1) = #A + #D - 1 := min_eq_right (le_of_lt hsumlt)
    have hlb : #A + #D - 1 ≤ #(A + D) := by simpa [this] using hcd
    have hub : #(A + D) ≤ #A + #D - 1 := by omega
    omega
  have hDsmall2 : #(A + D) + 2 ≤ p := by
    have := card_le_card hleft
    omega
  by_cases hD2 : 2 ≤ #D
  · exact Or.inr ⟨hD2, hDlt, hDsmall2, hDeq⟩
  · have hD1 : #D = 1 := by
      have : 0 < #D := card_pos.mpr hDne
      omega
    rcases card_eq_one.mp hD1 with ⟨x, hx⟩
    have hx0 : x = 0 := by
      have : (0 : ZMod p) ∈ ({x} : Finset (ZMod p)) := by
        simpa [hx] using h0D
      exact (mem_singleton.mp this).symm
    exact Or.inl (by simp [hx, hx0])

/-- **One-sided Vosper.** If `0 ∈ B`, `#B ≥ 2`, `#(A + B) = #A + #B - 1` and
`#(A + B) + 2 ≤ p`, then `A` is an arithmetic progression. -/
lemma vosper_progression_left_zero (hp : p.Prime) {A B : Finset (ZMod p)}
    (h0 : (0 : ZMod p) ∈ B) (hB : 2 ≤ #B)
    (hsmall : #(A + B) + 2 ≤ p)
    (heq : #(A + B) = #A + #B - 1) :
    IsAP A := by
  classical
  have : NeZero p := prime_neZero hp
  generalize hBn : #B = n
  induction n using Nat.strong_induction_on generalizing A B with
  | ind n IH =>
    have hAne : A.Nonempty := nonempty_of_critical hB heq
    have hA_lt : #A < p := by
      have := card_le_card (subset_add_of_mem_zero (A := A) h0)
      omega
    by_cases hB2 : #B = 2
    · rcases card_two_zero h0 hB2 with ⟨d, hd, hBeq⟩
      have hsum : A + B = A ∪ (d +ᵥ A) := by
        simpa [hBeq] using add_pair A d
      have hover : #(A ∩ (d +ᵥ A)) = #A - 1 := by
        apply overlap_of_pair
        have : #(A + B) = #A + 1 := by
          rw [heq, hB2]
          omega
        simpa [hsum] using this
      exact IsAP.of_maximal_shift_overlap hp hd hA_lt hover
        (Nat.succ_le_of_lt (card_pos.mpr hAne))
    · have hBgt : 2 < #B := lt_of_le_of_ne hB (Ne.symm hB2)
      set S := A + B
      set T := S + B
      set E := T \ S
      have hSsub : S ⊆ T := subset_add_of_mem_zero (A := S) h0
      have hSne : S.Nonempty := card_add_zero h0 hAne
      have hTle : #T ≤ p := by
        simpa [card_univ_zmod] using card_le_card (subset_univ (s := T))
      have hTlb : min p (#S + #B - 1) ≤ #T :=
        ZMod.cauchy_davenport hp hSne (nonempty_of_two_le hB)
      have hSsmall : #S + 2 ≤ p := hsmall
      have hEge : 2 ≤ #E :=
        two_le_davenport_excess hSsub hTle hTlb hBgt hSsmall
      have hEne : E.Nonempty := card_pos.mp (by omega)
      by_cases hAap : IsAP A
      · exact hAap
      · have hD0 : ∀ e ∈ E, davenportTransform A B e = {0} := by
          intro e heE
          rcases davenport_critical hp h0 hAne hsmall heq
              (by simpa [E, T, S] using heE) with h | h
          · exact h
          · rcases h with ⟨hD2, hDlt, hDsmall2, hDeq⟩
            have : IsAP A :=
              IH #(davenportTransform A B e) (by simpa [hBn] using hDlt)
                (mem_davenportTransform.mpr ⟨h0, by simpa using (mem_sdiff.mp heE).2⟩)
                hD2 hDsmall2 hDeq rfl
            exact (hAap this).elim
        set Bx := B.erase 0
        have hBx : #Bx = #B - 1 := card_erase_of_mem h0
        have hAdisj : Disjoint A (E + Bx.image fun z => -z) := by
          refine disjoint_left.mpr ?_
          intro x hxA hxR
          rcases mem_add.mp hxR with ⟨e, heE, z, hz, hxz⟩
          rcases mem_image.mp hz with ⟨b, hb, hz⟩
          have hbB : b ∈ B := (mem_erase.mp hb).2
          have hxeq : x = e + -b := by rw [← hxz, hz]
          have : e = x + b := eq_add_of_vadd_neg hxeq
          have heS : e ∈ S :=
            mem_add.mpr ⟨x, hxA, b, hbB, this.symm⟩
          exact (mem_sdiff.mp heE).2 heS
        have hEsub : E + Bx.image (fun z => -z) ⊆ S := by
          intro x hx
          rcases mem_add.mp hx with ⟨e, heE, z, hz, rfl⟩
          rcases mem_image.mp hz with ⟨b, hb, rfl⟩
          have hb0 : b ≠ 0 := (mem_erase.mp hb).1
          have hbB : b ∈ B := (mem_erase.mp hb).2
          have hbD : b ∉ davenportTransform A B e := by
            have := hD0 e heE
            simp [this, hb0]
          have hbR : b ∈ davenportRemainder A B e := by
            have ⟨hu, _⟩ := davenport_partition A B e
            have : b ∈ davenportTransform A B e ∪ davenportRemainder A B e := by
              simpa [hu] using hbB
            simp [mem_union, hbD] at this
            exact this
          have : e - b ∈ A + B := (mem_davenportRemainder.mp hbR).2
          simpa [S, sub_eq_add_neg] using this
        have hunion : A ∪ (E + Bx.image fun z => -z) ⊆ S :=
          union_subset (subset_add_of_mem_zero (A := A) h0) hEsub
        have hnegcard : #(Bx.image fun z => -z) = #Bx := card_neg_image Bx
        have hBxne : Bx.Nonempty := by
          have : 0 < #Bx := by omega
          exact card_pos.mp this
        have hnegne : (Bx.image fun z => -z).Nonempty := hBxne.image _
        have hEnf : E + Bx.image (fun z => -z) ≠ univ := by
          intro h
          have hinter : A ∩ (E + Bx.image fun z => -z) = ∅ :=
            disjoint_iff_inter_eq_empty.mp hAdisj
          rw [h, inter_univ] at hinter
          exact hAne.ne_empty hinter
        have hElb : #E + #Bx - 1 ≤ #(E + Bx.image fun z => -z) := by
          have hsmallE : #(E + Bx.image fun z => -z) < p :=
            card_lt_of_ne_univ hEnf
          have hcd := ZMod.cauchy_davenport hp hEne hnegne
          have : min p (#E + #(Bx.image fun z => -z) - 1) = #E + #Bx - 1 := by
            rw [hnegcard]
            exact min_eq_right (by omega)
          simpa [this] using hcd
        have hSge : #A + #(E + Bx.image fun z => -z) ≤ #S := by
          have := card_union_of_disjoint hAdisj
          have : #(A ∪ (E + Bx.image fun z => -z)) ≤ #S := card_le_card hunion
          omega
        have hE1 : #E ≤ 1 := by
          simp only [S] at hSge heq
          omega
        omega

/-- If `B = apSegment 0 d n` with `d ≠ 0` and `n ≥ 2`, `#A ≥ 2`, `#(A + B) = #A + n - 1` and
`#(A + B) + 2 ≤ p`, then `A` is a progression of the same step `d`. -/
lemma vosper_left_with_right_ap_zero (hp : p.Prime) {A : Finset (ZMod p)} {d : ZMod p}
    {n : ℕ} (hA : 2 ≤ #A) (hd : d ≠ 0) (hn : 2 ≤ n)
    (hsmall : #(A + apSegment 0 d n) + 2 ≤ p)
    (heq : #(A + apSegment 0 d n) = #A + n - 1) :
    ∃ a, A = apSegment a d #A := by
  classical
  have hn2 : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rcases hn2 with ⟨m, rfl⟩
  induction m generalizing A with
  | zero =>
    have hB : apSegment 0 d 2 = {0, d} := apSegment_two d
    have hsum : A + apSegment 0 d 2 = A ∪ (d +ᵥ A) := by
      simpa [hB] using add_pair A d
    have hsumeq : #(A + apSegment 0 d 2) = #A + 1 := heq
    have h0 : (0 : ZMod p) ∈ apSegment 0 d 2 := by simp [hB]
    have hA_lt : #A < p := by
      have := card_le_card (subset_add_of_mem_zero (A := A) h0)
      omega
    have hover : #(A ∩ (d +ᵥ A)) = #A - 1 := by
      apply overlap_of_pair
      simpa [hsum] using hsumeq
    exact apSegment_from_maximal_shift_overlap hp hd hA_lt hover (by omega)
  | succ m ih =>
    set D := apSegment 0 d (m + 2)
    set C := A + D
    have hsumeq : #(A + apSegment 0 d (m + 3)) = #A + (m + 3) - 1 := heq
    have hsumeq' : #(A + apSegment 0 d (m + 3)) = #A + m + 2 := by omega
    have hbound : #A + m + 4 ≤ p := by
      have : #A + m + 2 + 2 ≤ p := by
        rw [← hsumeq']
        exact hsmall
      omega
    have hDecomp : D + ({0, d} : Finset (ZMod p)) = apSegment 0 d (m + 3) :=
      apSegment_succ_pair 0 d (m + 1)
    have hfinal : C + ({0, d} : Finset (ZMod p)) = A + apSegment 0 d (m + 3) := by
      calc
        C + ({0, d} : Finset (ZMod p))
            = (A + D) + ({0, d} : Finset (ZMod p)) := rfl
        _ = A + (D + ({0, d} : Finset (ZMod p))) := add_assoc _ _ _
        _ = A + apSegment 0 d (m + 3) := by rw [hDecomp]
    have hAne : A.Nonempty := nonempty_of_two_le hA
    have hDne : D.Nonempty := ⟨0, mem_apSegment.mpr ⟨0, by omega, by simp⟩⟩
    have hDle : m + 2 ≤ p := by omega
    have hDcard : #D = m + 2 := card_apSegment hp hd hDle
    have hpair : #({0, d} : Finset (ZMod p)) = 2 := card_pair_of_ne hd
    have hpairne : ({0, d} : Finset (ZMod p)).Nonempty := ⟨0, by simp⟩
    have hClb : #A + (m + 1) ≤ #C := by
      have hcd := ZMod.cauchy_davenport hp hAne hDne
      have hsumlt : #A + #D - 1 < p := by omega
      have : min p (#A + #D - 1) = #A + #D - 1 := min_eq_right (le_of_lt hsumlt)
      have : #A + #D - 1 ≤ #C := by simpa [this, C] using hcd
      omega
    have hCne : C.Nonempty :=
      card_add_zero (by simp [D]; exact mem_apSegment.mpr ⟨0, by omega, by simp⟩) hAne
    have hCupper : #C ≤ #A + (m + 1) := by
      have hcd := ZMod.cauchy_davenport hp hCne hpairne
      have hfinal_card : #(C + ({0, d} : Finset (ZMod p))) = #A + m + 2 := by
        rw [hfinal, hsumeq']
      have hmin : min p (#C + 1) ≤ #A + m + 2 := by
        have : #C + #({0, d} : Finset (ZMod p)) - 1 = #C + 1 := by omega
        simpa [this, hfinal_card] using hcd
      by_contra hge
      cases lt_or_ge (#C + 1) p with
      | inl hlt =>
        have : #C + 1 ≤ #A + m + 2 := by
          simpa [min_eq_right (le_of_lt hlt)] using hmin
        omega
      | inr hge' =>
        have : p ≤ #A + m + 2 := by
          simpa [min_eq_left hge'] using hmin
        omega
    have hCeq : #C = #A + (m + 1) := le_antisymm hCupper hClb
    have hDsub : D ⊆ apSegment 0 d (m + 3) := by
      intro x hx
      rcases mem_apSegment.mp hx with ⟨i, hi, rfl⟩
      exact mem_apSegment.mpr ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
    have hCsub : C ⊆ A + apSegment 0 d (m + 3) := add_subset_add_left hDsub
    have hCsmall : #C + 2 ≤ p := by
      have := card_le_card hCsub
      omega
    have hCeq' : #(A + D) = #A + (m + 2) - 1 := by
      have : #C = #A + (m + 2) - 1 := by omega
      simpa [C] using this
    exact ih hA (by omega : 2 ≤ m + 2) hCsmall hCeq'

end Vosper
