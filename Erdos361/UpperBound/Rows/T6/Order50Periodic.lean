module

public import Erdos361.Certificates.T6Order50.Cores
public import Erdos361.UpperBound.Shared.KneserQuotient
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod

/-! # The periodic parity branch at order 50 -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.T6

open OpenMathAgents (addStab sumFinset)
open Shared

/-- Reduction of the primary parity coordinate from order 25 to order 5. -/
def order25Mod5 : ZMod 25 →+ ZMod 5 := (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)).toAddMonoidHom

/-- A full fiber of reduction modulo five. -/
def order25FullFiber (r : ZMod 5) : Finset (ZMod 25) :=
  Finset.univ.filter fun x => order25Mod5 x = r

private theorem order25FullFiber_card (r : ZMod 5) : (order25FullFiber r).card = 5 :=
  (by decide +kernel : ∀ y : ZMod 5, (order25FullFiber y).card = 5) r

private theorem order25Mod5_val (x : ZMod 25) : (order25Mod5 x).val = x.val % 5 :=
  (by decide +kernel : ∀ y : ZMod 25, (order25Mod5 y).val = y.val % 5) x

private def liftFive (x : ZMod 5) : ZMod 25 := ((5 * x.val : ℕ) : ZMod 25)

private def divideFive (x : ZMod 25) : ZMod 5 := ((x.val / 5 : ℕ) : ZMod 5)

private theorem liftFive_add (x y : ZMod 5) : liftFive (x + y) = liftFive x + liftFive y :=
  (by decide +kernel : ∀ a b : ZMod 5, liftFive (a + b) = liftFive a + liftFive b) x y

private theorem liftFive_divideFive (x : ZMod 25) (hx : order25Mod5 x = 0) : liftFive (divideFive x) = x :=
  (by decide +kernel : ∀ y : ZMod 25, order25Mod5 y = 0 → liftFive (divideFive y) = y) x hx

private theorem sumFinset_three_periodic {G : Type} [AddCommGroup G] [DecidableEq G]
    (X Y Z : Finset G) : sumFinset (![X, Y, Z] : Fin 3 → Finset G) = X + Y + Z := by
  change 0 + X + Y + Z = X + Y + Z
  rw [zero_add]

/-- The zero fiber of the even support has at most two points, by Cauchy–Davenport
on the image of division by five. -/
theorem order50_periodic_zeroFiber_card {E : Finset (ZMod 25)} (hzero : 0 ∈ E)
    (hmiss : (10 : ZMod 25) ∉ E + E + E) :
    (E.filter fun x => order25Mod5 x = 0).card ≤ 2 := by
  let F := E.filter fun x => order25Mod5 x = 0
  let D := F.image divideFive
  have hF₀ : 0 ∈ F := Finset.mem_filter.mpr ⟨hzero, map_zero _⟩
  have hDne : D.Nonempty := ⟨divideFive 0, Finset.mem_image_of_mem _ hF₀⟩
  have hDcard : D.card = F.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy h
    have hx' := liftFive_divideFive x (Finset.mem_filter.mp hx).2
    have hy' := liftFive_divideFive y (Finset.mem_filter.mp hy).2
    rw [← hx', ← hy', h]
  have hmiss' : (2 : ZMod 5) ∉ D + D + D := by
    intro h
    obtain ⟨s, hs, z', hz', hsum⟩ := Finset.mem_add.mp h
    obtain ⟨x', hx', y', hy', hxy⟩ := Finset.mem_add.mp hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
    obtain ⟨hxE, hx0⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyE, hy0⟩ := Finset.mem_filter.mp hy
    obtain ⟨hzE, hz0⟩ := Finset.mem_filter.mp hz
    have htwo : liftFive 2 = (10 : ZMod 25) := by decide +kernel
    have hxyz : x + y + z = (10 : ZMod 25) := by
      rw [← liftFive_divideFive x hx0, ← liftFive_divideFive y hy0, ← liftFive_divideFive z hz0,
        ← liftFive_add, ← liftFive_add, hxy, hsum, htwo]
    exact hmiss (Finset.mem_add.mpr ⟨x + y, Finset.mem_add.mpr ⟨x, hxE, y, hyE, rfl⟩, z, hzE, hxyz⟩)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hslot (i : Fin 3) : (![D, D, D] : Fin 3 → Finset (ZMod 5)) i = D := by
    fin_cases i <;> rfl
  have hbound := cauchyDavenportMulti 5 3 (![D, D, D] : Fin 3 → Finset (ZMod 5))
    (by decide) (fun i => by rw [hslot i]; exact hDne)
  simp only [sumFinset_three_periodic, Fin.sum_univ_three, hslot] at hbound
  have hlt : (D + D + D).card < 5 := by
    simpa only [ZMod.card] using Finset.card_lt_univ_of_notMem hmiss'
  change F.card ≤ 2
  omega

private theorem order25_mixed_index {E O : Finset (ZMod 25)} (hE : E.Nonempty) (hO : O.Nonempty)
    (hmiss : (10 : ZMod 25) ∉ E + O + O) (hperiod : ¬Aperiodic (E + O + O)) :
    (addStab (E + O + O)).index = 5 := by
  let W := E + O + O
  let K := addStab W
  have hdiv : K.index ∣ 25 := by simpa only [Nat.card_zmod] using K.index_dvd_card
  have hib : K.index < 26 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 25) hdiv)
  have hd : ∀ d : Fin 26, d.val ∣ 25 → d.val = 1 ∨ d.val = 5 ∨ d.val = 25 := by decide +kernel
  change K.index = 5
  rcases hd ⟨K.index, hib⟩ hdiv with h | h | h
  · exfalso
    have htop : K = ⊤ := AddSubgroup.index_eq_one.mp h
    obtain ⟨x, hx⟩ := hE
    obtain ⟨y, hy⟩ := hO
    let s := x + y + y
    have hs : s ∈ W := Finset.mem_add.mpr ⟨x + y, Finset.mem_add.mpr ⟨x, hx, y, hy, rfl⟩, y, hy, rfl⟩
    have hg : (10 : ZMod 25) - s ∈ K := by rw [htop]; trivial
    have hstab : ((10 : ZMod 25) - s) +ᵥ W = W := hg
    apply hmiss
    change (10 : ZMod 25) ∈ W
    rw [← hstab]
    exact Finset.mem_vadd_finset.mpr ⟨s, hs, by simp [vadd_eq_add]⟩
  · exact h
  · exfalso
    have hcard : Nat.card K * K.index = 25 := by rw [K.card_mul_index, Nat.card_zmod]
    change K.index = 25 at h
    have hK : K = ⊥ := AddSubgroup.card_eq_one.mp (by rw [h] at hcard; omega)
    exact hperiod ((aperiodic_iff_addStab_eq_bot W).mpr hK)

/-- A periodic mixed word has two even and two odd image labels modulo five.
The original ranks are at least seven and at most ten, respectively. -/
theorem order50_periodic_image_ranks {E O : Finset (ZMod 25)} (hzero : 0 ∈ E)
    (hcard : E.card + O.card = 17) (heven : E.card ≤ 8)
    (hmiss : (10 : ZMod 25) ∉ E + O + O) (hperiod : ¬Aperiodic (E + O + O)) :
    (E.image order25Mod5).card = 2 ∧ (O.image order25Mod5).card = 2 ∧
      7 ≤ E.card ∧ O.card ≤ 10 := by
  let A : Fin 3 → Finset (ZMod 25) := ![E, O, O]
  let K := addStab (E + O + O)
  have hO : O.Nonempty := Finset.card_pos.mp (by omega)
  have hindex : K.index = 5 := order25_mixed_index ⟨0, hzero⟩ hO hmiss hperiod
  have hdiv : K.index ∣ 25 := by rw [hindex]; decide
  have hkerIndex := ker_castHom_index K hdiv
  have hnormalize {d : ℕ} (hd : d ∣ 25) (heq : d = 5) :
      (ZMod.castHom hd (ZMod d)).toAddMonoidHom.ker = order25Mod5.ker := by
    subst d
    rfl
  have hker : order25Mod5.ker = addStab (sumFinset A) := by
    rw [sumFinset_three_periodic E O O]
    exact (hnormalize hdiv hindex).symm.trans hkerIndex
  have hAn (i : Fin 3) : (A i).Nonempty := by fin_cases i <;> first | exact ⟨0, hzero⟩ | exact hO
  have hsurj : Function.Surjective order25Mod5 := ZMod.castHom_surjective (by decide : 5 ∣ 25)
  obtain ⟨_, _, _, hmiss', hsizes⟩ := kneser_of_ker_eq order25Mod5 hsurj (by decide : 1 ≤ 3) A hAn hker
  have hm : (10 : ZMod 25) ∉ sumFinset A := by rwa [sumFinset_three_periodic E O O]
  have hcounts := (hmiss' 10 hm).2
  have hEsize := hsizes 0
  have hOsize := hsizes 1
  have hA₀ : A 0 = E := rfl
  have hA₁ : A 1 = O := rfl
  have hA₂ : A 2 = O := rfl
  simp only [Fin.sum_univ_three, hA₀, hA₁, hA₂, ZMod.card] at hcounts hEsize hOsize
  have hEpos : 0 < (E.image order25Mod5).card :=
    Finset.card_pos.mpr ⟨order25Mod5 0, Finset.mem_image_of_mem _ hzero⟩
  omega

private theorem pair_of_card_two_zero {α : Type*} [DecidableEq α] [Zero α] {s : Finset α}
    (hc : s.card = 2) (hzero : 0 ∈ s) : ∃ x : α, x ≠ 0 ∧ s = {0, x} := by
  have hcard : (s.erase 0).card = 1 := by rw [Finset.card_erase_of_mem hzero, hc]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  have hxmem : x ∈ s.erase 0 := by rw [hx]; simp
  exact ⟨x, (Finset.mem_erase.mp hxmem).1, by rw [← Finset.insert_erase hzero, hx]⟩

private theorem order25FullFiber_disjoint {a b : ZMod 5} (hab : a ≠ b) :
    Disjoint (order25FullFiber a) (order25FullFiber b) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  exact hab ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)

/-- The periodic mixed branch has seven even and ten odd labels. The even labels
are two points in the zero fiber and one full nonzero fiber. The odd labels are two full fibers. -/
theorem order50_periodic_shape {E O : Finset (ZMod 25)} (hzero : 0 ∈ E)
    (hcard : E.card + O.card = 17) (heven : E.card ≤ 8)
    (hmissEven : (10 : ZMod 25) ∉ E + E + E) (hmiss : (10 : ZMod 25) ∉ E + O + O)
    (hperiod : ¬Aperiodic (E + O + O)) :
    E.card = 7 ∧ O.card = 10 ∧
      ∃ (z : ZMod 25) (c a b : ZMod 5), z ≠ 0 ∧ order25Mod5 z = 0 ∧ c ≠ 0 ∧ a.val < b.val ∧
        E = {0, z} ∪ order25FullFiber c ∧ O = order25FullFiber a ∪ order25FullFiber b := by
  obtain ⟨hEr, hOr, hEmin, _⟩ := order50_periodic_image_ranks hzero hcard heven hmiss hperiod
  have h0 : 0 ∈ E.image order25Mod5 := Finset.mem_image.mpr ⟨0, hzero, map_zero _⟩
  obtain ⟨c, hc, hclasses⟩ := pair_of_card_two_zero hEr h0
  let E₀ := E.filter fun x => order25Mod5 x = 0
  let E₁ := E.filter fun x => order25Mod5 x = c
  have hEsplit : E = E₀ ∪ E₁ := by
    ext x
    simp only [E₀, E₁, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      have hcl := Finset.mem_image_of_mem order25Mod5 hx
      rw [hclasses, Finset.mem_insert, Finset.mem_singleton] at hcl
      exact hcl.elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)
    · exact fun h => h.elim And.left And.left
  have hEdisj : Disjoint E₀ E₁ := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact hc ((Finset.mem_filter.mp hy).2.symm.trans (Finset.mem_filter.mp hx).2)
  have hEadd : E.card = E₀.card + E₁.card := by rw [hEsplit, Finset.card_union_of_disjoint hEdisj]
  have hE₀ : E₀.card ≤ 2 := order50_periodic_zeroFiber_card hzero hmissEven
  have hE₁sub : E₁ ⊆ order25FullFiber c := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  have hE₁ : E₁.card ≤ 5 := by
    simpa only [order25FullFiber_card] using Finset.card_le_card hE₁sub
  have hEcard : E.card = 7 := by omega
  have hOcard : O.card = 10 := by omega
  have hE₁eq : E₁ = order25FullFiber c :=
    Finset.eq_of_subset_of_card_le hE₁sub (by rw [order25FullFiber_card]; omega)
  have hE₀zero : 0 ∈ E₀ := Finset.mem_filter.mpr ⟨hzero, map_zero _⟩
  obtain ⟨z, hz, hE₀eq⟩ := pair_of_card_two_zero (show E₀.card = 2 by omega) hE₀zero
  have hzmem : z ∈ E₀ := by rw [hE₀eq]; simp
  have hEeq : E = {0, z} ∪ order25FullFiber c := by rw [hEsplit, hE₀eq, hE₁eq]
  obtain ⟨a, b, hab, hOclasses⟩ := Finset.card_eq_two.mp hOr
  have hOsub : O ⊆ order25FullFiber a ∪ order25FullFiber b := by
    intro x hx
    have him := Finset.mem_image_of_mem order25Mod5 hx
    rw [hOclasses, Finset.mem_insert, Finset.mem_singleton] at him
    exact Finset.mem_union.mpr (him.imp
      (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hOeq : O = order25FullFiber a ∪ order25FullFiber b := by
    apply Finset.eq_of_subset_of_card_le hOsub
    rw [Finset.card_union_of_disjoint (order25FullFiber_disjoint hab), order25FullFiber_card,
      order25FullFiber_card, hOcard]
  have hab' : a.val ≠ b.val := fun h => hab (ZMod.val_injective 5 h)
  refine ⟨hEcard, hOcard, ?_⟩
  rcases lt_or_gt_of_ne hab' with h | h
  · exact ⟨z, c, a, b, hz, (Finset.mem_filter.mp hzmem).2, hc, h, hEeq, hOeq⟩
  · exact ⟨z, c, b, a, hz, (Finset.mem_filter.mp hzmem).2, hc, h, hEeq, by rwa [Finset.union_comm]⟩

open Erdos361.Certificates.T6Order50 in
/-- The two periodic parity fibers agree with a candidate in the checked order-50 list. -/
theorem order50_periodic_certificate_fibers {E O : Finset (ZMod 25)} (hzero : 0 ∈ E)
    (hcard : E.card + O.card = 17) (heven : E.card ≤ 8)
    (hmissEven : (10 : ZMod 25) ∉ E + E + E) (hmiss : (10 : ZMod 25) ∉ E + O + O)
    (hperiod : ¬Aperiodic (E + O + O)) :
    ∃ z c a b : ℕ, (1 ≤ z ∧ z ≤ 4) ∧ (1 ≤ c ∧ c ≤ 4) ∧ a < b ∧ b < 5 ∧
      (∀ x : ZMod 25, x ∈ E ↔ x.val ∈ periodicEven (5 * z) c) ∧
      (∀ x : ZMod 25, x ∈ O ↔ x.val ∈ periodicOdd a b) ∧
      lift (periodicEven (5 * z) c) (periodicOdd a b) ∈ periodicCandidates := by
  obtain ⟨_, _, z, c, a, b, hz, hz₀, hc, hab, hE, hO⟩ :=
    order50_periodic_shape hzero hcard heven hmissEven hmiss hperiod
  have hzmod : z.val % 5 = 0 := by rw [← order25Mod5_val, hz₀, ZMod.val_zero]
  have hzval : 0 < z.val := Nat.pos_of_ne_zero fun h => hz (ZMod.val_injective 25 (by simpa using h))
  have hcval : 0 < c.val := Nat.pos_of_ne_zero fun h => hc (ZMod.val_injective 5 (by simpa using h))
  have hzlt : z.val < 25 := z.val_lt
  have hclt : c.val < 5 := c.val_lt
  have hblt : b.val < 5 := b.val_lt
  have hmul : 5 * (z.val / 5) = z.val := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hzmod)
  have hzbd : 1 ≤ z.val / 5 ∧ z.val / 5 ≤ 4 := by omega
  have hcbd : 1 ≤ c.val ∧ c.val ≤ 4 := by omega
  have hv0 (x : ZMod 25) : x = 0 ↔ x.val = 0 := by
    rw [← ZMod.val_zero (n := 25)]
    exact (ZMod.val_injective 25).eq_iff.symm
  have hveq (x y : ZMod 25) : x = y ↔ x.val = y.val := (ZMod.val_injective 25).eq_iff.symm
  have hvclass (x : ZMod 25) (y : ZMod 5) : order25Mod5 x = y ↔ x.val % 5 = y.val := by
    rw [← order25Mod5_val]
    exact (ZMod.val_injective 5).eq_iff.symm
  refine ⟨z.val / 5, c.val, a.val, b.val, hzbd, hcbd, hab, hblt, ?_, ?_,
    mem_periodicCandidates hzbd hcbd hab hblt⟩
  · intro x
    simp only [hE, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, order25FullFiber,
      Finset.mem_filter, Finset.mem_univ, periodicEven, List.mem_filter, List.mem_range,
      Bool.or_eq_true, beq_iff_eq, x.val_lt, true_and, hv0 x, hveq x z, hvclass x c, hmul, or_assoc]
  · intro x
    simp only [hO, Finset.mem_union, order25FullFiber, Finset.mem_filter, Finset.mem_univ,
      periodicOdd, List.mem_filter, List.mem_range, Bool.or_eq_true, beq_iff_eq, x.val_lt,
      true_and, hvclass x a, hvclass x b]

end Erdos361.T6
