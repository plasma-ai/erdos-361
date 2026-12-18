module

public import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Algebra.BigOperators.Fin

/-! # The parity reduction for a rank-17 core at order 50 -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.T6

open OpenMathAgents (sumFinset)
open Shared

/-- The CRT coordinates are parity and the residue modulo 25. -/
def order50CRT : ZMod 50 ≃+* ZMod 2 × ZMod 25 := ZMod.chineseRemainder (m := 2) (n := 25) (by decide)

/-- The primary residues of one parity of the core. -/
def order50Fiber (Q : Finset (ZMod 50)) (i : ZMod 2) : Finset (ZMod 25) :=
  (Q.filter fun x => (order50CRT x).1 = i).image fun x => (order50CRT x).2

/-- CRT preserves the cardinality of a core on each parity fiber. -/
theorem order50Fiber_card (Q : Finset (ZMod 50)) (i : ZMod 2) :
    (order50Fiber Q i).card = (Q.filter fun x => (order50CRT x).1 = i).card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy heq
  exact order50CRT.injective (Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) heq)

/-- The two parity fibers partition the core. -/
theorem order50Fiber_card_add (Q : Finset (ZMod 50)) :
    (order50Fiber Q 0).card + (order50Fiber Q 1).card = Q.card := by
  have hparity : ∀ x : ZMod 2, x ≠ 0 ↔ x = 1 := by decide +kernel
  rw [order50Fiber_card, order50Fiber_card]
  simpa only [hparity] using Finset.card_filter_add_card_filter_not (s := Q) (fun x => (order50CRT x).1 = 0)

/-- Any three fibers of total even parity omit the primary target in their sum. -/
theorem order50Fiber_omits {Q : Finset (ZMod 50)} (hQ : (10 : ZMod 50) ∉ Q + Q + Q)
    {i j k : ZMod 2} (hparity : i + j + k = 0) :
    (10 : ZMod 25) ∉ order50Fiber Q i + order50Fiber Q j + order50Fiber Q k := by
  intro h
  obtain ⟨w, hw, z', hz', hsum⟩ := Finset.mem_add.mp h
  obtain ⟨x', hx', y', hy', hxy⟩ := Finset.mem_add.mp hw
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
  obtain ⟨hxQ, hx₁⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyQ, hy₁⟩ := Finset.mem_filter.mp hy
  obtain ⟨hzQ, hz₁⟩ := Finset.mem_filter.mp hz
  have hcast : order50CRT (10 : ZMod 50) = (0, 10) := by
    change order50CRT ((10 : ℕ) : ZMod 50) = (0, 10)
    rw [map_natCast]
    decide +kernel
  have hsum' : x + y + z = (10 : ZMod 50) := order50CRT.injective (by
    rw [map_add, map_add, hcast]
    apply Prod.ext
    · change (order50CRT x).1 + (order50CRT y).1 + (order50CRT z).1 = 0
      rwa [hx₁, hy₁, hz₁]
    · change (order50CRT x).2 + (order50CRT y).2 + (order50CRT z).2 = 10
      rwa [hxy])
  exact hQ (hsum' ▸ Finset.mem_add.mpr ⟨_, Finset.mem_add.mpr ⟨_, hxQ, _, hyQ, rfl⟩, _, hzQ, rfl⟩)

private theorem divisors25 : ∀ d : Fin 26, d.val ∣ 25 → d.val = 1 ∨ d.val = 5 ∨ d.val = 25 := by
  decide +kernel

private theorem sumFinset_three {G : Type} [AddCommGroup G] [DecidableEq G] (X Y Z : Finset G) :
    sumFinset (![X, Y, Z] : Fin 3 → Finset G) = X + Y + Z := by
  change 0 + X + Y + Z = X + Y + Z
  rw [zero_add]

private theorem triple_aperiodic25 {E : Finset (ZMod 25)} (hE : 0 ∈ E)
    (hmiss : (10 : ZMod 25) ∉ E + E + E) : Aperiodic (E + E + E) := by
  let X : Fin 3 → Finset (ZMod 25) := ![E, E, E]
  have hX : ∀ i, X i = E := fun i => by
    fin_cases i <;> rfl
  obtain ⟨d, hd, hd₀, hpre, hap, -, -, -⟩ :=
    kneserZModQuotient 25 3 X (by decide) (fun i => by rw [hX]; exact ⟨0, hE⟩)
  have hd' : d < 26 := lt_of_le_of_lt (Nat.le_of_dvd (by decide : 0 < 25) hd) (by decide)
  have hchange : sumFinset X = E + E + E := sumFinset_three E E E
  rw [hchange] at hpre
  obtain h | h | h := divisors25 ⟨d, hd'⟩ hd
  · exfalso
    have h0 : ((10 : ZMod 25).cast : ZMod d) = 0 := by
      change (((10 : ℕ) : ZMod 25).cast : ZMod d) = 0
      rw [ZMod.cast_natCast hd, ZMod.natCast_eq_zero_iff]
      change d = 1 at h
      rw [h]
      decide
    apply hmiss ((hpre _).mpr ?_)
    rw [h0]
    exact (OpenMathAgents.mem_sumFinset_iff _ _).mpr
      ⟨fun _ => 0, fun i => Finset.mem_image.mpr ⟨0, hX i ▸ hE, ZMod.cast_zero⟩, by simp⟩
  · exfalso
    have h0 : ((10 : ZMod 25).cast : ZMod d) = 0 := by
      change (((10 : ℕ) : ZMod 25).cast : ZMod d) = 0
      rw [ZMod.cast_natCast hd, ZMod.natCast_eq_zero_iff]
      change d = 5 at h
      rw [h]
      decide
    apply hmiss ((hpre _).mpr ?_)
    rw [h0]
    exact (OpenMathAgents.mem_sumFinset_iff _ _).mpr
      ⟨fun _ => 0, fun i => Finset.mem_image.mpr ⟨0, hX i ▸ hE, ZMod.cast_zero⟩, by simp⟩
  · change d = 25 at h
    subst d
    simpa only [ZMod.cast_id', Finset.image_id, hchange] using hap

/-- Order 50 forces at least nine odd labels before the mixed sum is split
by its stabilizer. -/
theorem order50_even_card_le {Q : Finset (ZMod 50)} (hzero : 0 ∈ Q)
    (hmiss : (10 : ZMod 50) ∉ Q + Q + Q) : (order50Fiber Q 0).card ≤ 8 := by
  let E := order50Fiber Q 0
  have hE : 0 ∈ E := Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨hzero, by simp⟩, by simp⟩
  have he := order50Fiber_omits hmiss (i := 0) (j := 0) (k := 0) (by simp)
  have hap := triple_aperiodic25 hE he
  have hlower := sum_card_le_of_aperiodic (k := 3) (by decide) (![E, E, E] : Fin 3 → Finset (ZMod 25))
    (fun i => by fin_cases i <;> exact ⟨0, hE⟩) (by simpa only [sumFinset_three] using hap)
  rw [Fin.sum_univ_three, sumFinset_three] at hlower
  change E.card + E.card + E.card ≤ (E + E + E).card + 2 at hlower
  have hlt : (E + E + E).card < 25 := by
    simpa only [ZMod.card] using Finset.card_lt_univ_of_notMem he
  change E.card ≤ 8
  omega

/-- In the aperiodic mixed branch the ranks are 8 and 9, the odd double has
exactly 17 labels, and the even fiber is the complement of its reflection. -/
theorem order50_aperiodic_parity {Q : Finset (ZMod 50)} (hzero : 0 ∈ Q) (hcard : Q.card = 17)
    (hmiss : (10 : ZMod 50) ∉ Q + Q + Q)
    (haper : Aperiodic (order50Fiber Q 0 + (order50Fiber Q 1 + order50Fiber Q 1))) :
    let E := order50Fiber Q 0
    let O := order50Fiber Q 1
    E.card = 8 ∧ O.card = 9 ∧ (O + O).card = 17 ∧ (10 : ZMod 25) ∉ O + O ∧
      E = Finset.univ \ (O + O).image (fun r => 10 - r) := by
  classical
  let E := order50Fiber Q 0
  let O := order50Fiber Q 1
  change E.card = 8 ∧ O.card = 9 ∧ (O + O).card = 17 ∧ (10 : ZMod 25) ∉ O + O ∧
    E = Finset.univ \ (O + O).image (fun r => 10 - r)
  have hE : 0 ∈ E := Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨hzero, by simp⟩, by simp⟩
  have hm : (10 : ZMod 25) ∉ E + O + O := order50Fiber_omits hmiss (by decide)
  have he : E.card ≤ 8 := order50_even_card_le hzero hmiss
  have hs : E.card + O.card = 17 := (order50Fiber_card_add Q).trans hcard
  have hOne : O.Nonempty := Finset.card_pos.mp (by omega)
  have hnonempty (i : Fin 3) : ((![E, O, O] : Fin 3 → Finset (ZMod 25)) i).Nonempty := by
    fin_cases i <;> first | exact ⟨0, hE⟩ | exact hOne
  have hsizes := sum_card_le_of_aperiodic (by decide : 1 ≤ 3) (![E, O, O] : Fin 3 → Finset (ZMod 25))
    hnonempty (by simpa only [sumFinset_three, add_assoc] using haper)
  rw [Fin.sum_univ_three, sumFinset_three] at hsizes
  change E.card + O.card + O.card ≤ (E + O + O).card + 2 at hsizes
  have hlt : (E + O + O).card < 25 := by
    simpa only [ZMod.card] using Finset.card_lt_univ_of_notMem hm
  have hEr : E.card = 8 := by omega
  have hOr : O.card = 9 := by omega
  have hOa : Aperiodic (O + O) := by
    have h : Aperiodic ((O + O) + E) := by simpa only [add_comm (O + O) E] using haper
    exact Aperiodic.of_add h
  have h₂ := sum_card_le_of_aperiodic (k := 2) (by decide) (![O, O] : Fin 2 → Finset (ZMod 25))
    (fun i => by fin_cases i <;> exact hOne) (show Aperiodic (0 + O + O) by simpa using hOa)
  change (∑ i : Fin 2, (![O, O] i).card) ≤ (0 + O + O).card + (2 - 1) at h₂
  rw [Fin.sum_univ_two, zero_add] at h₂
  change O.card + O.card ≤ (O + O).card + 1 at h₂
  let R := (O + O).image (fun r : ZMod 25 => 10 - r)
  have hR : R.card = (O + O).card := Finset.card_image_of_injective _ sub_right_injective
  have hsub : E ⊆ Finset.univ \ R := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hmem
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hmem
    apply hm
    rw [add_assoc]
    exact Finset.mem_add.mpr ⟨_, hx, y, hy, sub_add_cancel 10 y⟩
  have hcR : (Finset.univ \ R).card = 25 - (O + O).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card, hR]
  have hcard₂ := Finset.card_le_card hsub
  have hOr₂ : (O + O).card = 17 := by omega
  have heq : E = Finset.univ \ R := Finset.eq_of_subset_of_card_le hsub (by rw [hcR, hOr₂, hEr])
  refine ⟨hEr, hOr, hOr₂, ?_, heq⟩
  intro ht
  apply hm
  rw [add_assoc]
  exact Finset.mem_add.mpr ⟨0, hE, _, ht, zero_add _⟩

end Erdos361.T6
