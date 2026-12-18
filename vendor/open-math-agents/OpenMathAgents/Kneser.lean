/-
Excerpt of `proofs/Erdos360.erdos_360.R1.H4.R1.H3.lean` from Left to Solve's
open-math-agents at 08673a086d873c7356819d670227d6bc3c7516d8, credited there to
the GitHub account green-notes.
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Released under the Apache 2.0 license as described in ../LICENSE and ../NOTICE.

Modified for Lean v4.36.0. See the accompanying README.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Linarith
import MiscYD.AddCombi.Kneser.Kneser

/-! # Kneser's theorem for several summands -/

@[expose] public section

namespace OpenMathAgents

section Kneser

open Finset Classical
open scoped Pointwise

/-- The stabilizer of `S` under translation, as an additive subgroup. -/
def addStab {G : Type} [AddCommGroup G] [DecidableEq G] (S : Finset G) : AddSubgroup G where
  carrier := {g : G | g +ᵥ S = S}
  zero_mem' := zero_vadd G S
  add_mem' {a b} ha hb := by
    change (a + b) +ᵥ S = S
    rw [add_vadd, hb, ha]
  neg_mem' {a} ha := by
    change -a +ᵥ S = S
    have h := congrArg ((-a) +ᵥ ·) ha
    simpa [← add_vadd] using h.symm

/-- An element stabilizes `S` when translating `S` by it leaves `S` unchanged. -/
lemma mem_addStab_iff {G : Type} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) (g : G) : g ∈ addStab S ↔ g +ᵥ S = S := Iff.rfl

/-- The elements of a subgroup `H` of a finite group, as a finset. -/
noncomputable def subFin {G : Type} [AddCommGroup G] [Fintype G] (H : AddSubgroup G) : Finset G :=
  Finset.univ.filter (· ∈ H)

/-- Membership in `subFin H` is membership in `H`. -/
@[simp]
lemma mem_subFin {G : Type} [AddCommGroup G] [Fintype G] (H : AddSubgroup G) (g : G) :
    g ∈ subFin H ↔ g ∈ H := by
  simp [subFin]

/-- The finset `subFin H` contains `0`. -/
lemma zero_mem_subFin {G : Type} [AddCommGroup G] [Fintype G] (H : AddSubgroup G) :
    (0 : G) ∈ subFin H := by
  simp [H.zero_mem]

/-- The finset `subFin H` is nonempty. -/
lemma subFin_nonempty {G : Type} [AddCommGroup G] [Fintype G] (H : AddSubgroup G) :
    (subFin H).Nonempty := ⟨0, zero_mem_subFin H⟩

private lemma vadd_subFin_eq {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) {x : G} (hx : x ∈ H) : x +ᵥ subFin H = subFin H := by
  ext y
  rw [mem_vadd_finset]
  constructor
  · rintro ⟨h, hh, rfl⟩
    rw [mem_subFin] at hh ⊢
    exact H.add_mem hx hh
  · intro hy
    rw [mem_subFin] at hy
    refine ⟨y - x, ?_, by simp⟩
    rw [mem_subFin]
    exact H.sub_mem hy hx

private lemma vadd_finset_add' {G : Type} [AddCommGroup G] [DecidableEq G]
    (g : G) (A B : Finset G) : g +ᵥ (A + B) = (g +ᵥ A) + B := by
  ext x
  simp only [mem_vadd_finset, mem_add]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    refine ⟨g +ᵥ a, ⟨a, ha, rfl⟩, b, hb, ?_⟩
    simp only [vadd_eq_add]; abel
  · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
    refine ⟨a + b, ⟨a, ha, b, hb, rfl⟩, ?_⟩
    simp only [vadd_eq_add]; abel

private lemma addStab_mono_add_left {G : Type} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) : addStab B ≤ addStab (A + B) := by
  intro g hg
  rw [mem_addStab_iff] at hg ⊢
  rw [add_comm A B, vadd_finset_add', hg, add_comm]

private lemma addStab_add_subFin {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (H : AddSubgroup G) : H ≤ addStab (A + subFin H) := by
  intro g hg
  rw [mem_addStab_iff, add_comm A (subFin H), vadd_finset_add', vadd_subFin_eq H hg, add_comm]

/-- A finset stabilized by `H` is a union of cosets of `H`, so its size is the number of
cosets it meets times `|H|`. -/
lemma card_of_le_addStab {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {S : Finset G} {H : AddSubgroup G} (hH : H ≤ addStab S) :
    S.card = (S.image (QuotientAddGroup.mk' H)).card * (subFin H).card := by
  let φ := QuotientAddGroup.mk' H
  rw [Finset.card_eq_sum_card_fiberwise (f := φ) (t := S.image φ)
    (fun x hx ↦ mem_image_of_mem φ hx)]
  have hfib : ∀ y ∈ S.image φ, (S.filter (fun x ↦ φ x = y)).card = (subFin H).card := by
    intro y hy
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.mp hy
    have heq : S.filter (fun x ↦ φ x = φ x₀) = x₀ +ᵥ subFin H := by
      ext x
      simp only [mem_filter, mem_vadd_finset, mem_subFin]
      constructor
      · rintro ⟨hx, hφ⟩
        have hd : x - x₀ ∈ H := by
          have h1 : (x : G ⧸ H) = (x₀ : G ⧸ H) := hφ
          rwa [QuotientAddGroup.eq_iff_sub_mem] at h1
        exact ⟨x - x₀, hd, by simp⟩
      · rintro ⟨h, hh, rfl⟩
        refine ⟨?_, ?_⟩
        · have hstab : h +ᵥ S = S := hH hh
          rw [← hstab, mem_vadd_finset]
          exact ⟨x₀, hx₀, add_comm h x₀⟩
        · simp [φ, QuotientAddGroup.mk'_apply, hh]
    rw [heq, card_vadd_finset]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

private lemma image_add_subFin {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (H : AddSubgroup G) :
    (A + subFin H).image (QuotientAddGroup.mk' H) = A.image (QuotientAddGroup.mk' H) := by
  ext y
  simp only [mem_image, mem_add]
  constructor
  · rintro ⟨z, ⟨a, ha, h, hh, rfl⟩, rfl⟩
    refine ⟨a, ha, ?_⟩
    rw [mem_subFin] at hh
    simp [QuotientAddGroup.mk'_apply, hh]
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a + 0, ⟨a, ha, 0, zero_mem_subFin H, rfl⟩, by simp⟩

/-- The size of `A + H` is the number of cosets of `H` that `A` meets times `|H|`. -/
lemma card_add_subFin {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (H : AddSubgroup G) :
    (A + subFin H).card = (A.image (QuotientAddGroup.mk' H)).card * (subFin H).card := by
  rw [card_of_le_addStab (addStab_add_subFin A H), image_add_subFin]

/-- The order of a subgroup divides the order of any larger subgroup. -/
lemma card_subFin_dvd_of_le {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {H₁ H : AddSubgroup G} (h : H₁ ≤ H) : (subFin H₁).card ∣ (subFin H).card := by
  have h1 : H₁ ≤ addStab (subFin H) := fun g hg ↦ vadd_subFin_eq H (h hg)
  rw [card_of_le_addStab h1]
  exact dvd_mul_left _ _

private lemma addStab_image_quot {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) : addStab (S.image (QuotientAddGroup.mk' (addStab S))) = ⊥ := by
  let K := addStab S
  let φ := QuotientAddGroup.mk' K
  ext q
  rw [AddSubgroup.mem_bot, mem_addStab_iff]
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective K q
  constructor
  · intro hq
    have hg : g ∈ K := by
      rw [mem_addStab_iff]
      ext x
      rw [mem_vadd_finset]
      constructor
      · rintro ⟨s, hs, rfl⟩
        have hmem : φ (g + s) ∈ S.image φ := by
          rw [← hq, mem_vadd_finset]
          exact ⟨φ s, mem_image_of_mem φ hs, by simp [φ]⟩
        obtain ⟨s', hs', hφ⟩ := mem_image.mp hmem
        have hdiff : (g + s) - s' ∈ K := by
          have h1 : φ (g + s) = φ s' := hφ.symm
          rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
            QuotientAddGroup.eq_iff_sub_mem] at h1
          exact h1
        have hstab : ((g + s) - s') +ᵥ S = S := hdiff
        rw [← hstab, mem_vadd_finset]
        exact ⟨s', hs', by simp⟩
      · intro hx
        have hmem : φ (x - g) ∈ S.image φ := by
          have hx' : φ x ∈ φ g +ᵥ (S.image φ) := by
            change φ x ∈ (QuotientAddGroup.mk' K) g +ᵥ (S.image φ)
            rw [hq]
            exact mem_image_of_mem φ hx
          rw [mem_vadd_finset] at hx'
          obtain ⟨y, hy, hyx⟩ := hx'
          have hy_eq : φ (x - g) = y := by
            have hyx' : φ g + y = φ x := hyx
            rw [map_sub, ← hyx', add_sub_cancel_left]
          exact hy_eq ▸ hy
        obtain ⟨s', hs', hφ⟩ := mem_image.mp hmem
        have hdiff : x - (g + s') ∈ K := by
          have h1 : φ (x - g) = φ s' := hφ.symm
          rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
            QuotientAddGroup.eq_iff_sub_mem] at h1
          convert h1 using 1; abel
        have hstab : (x - (g + s')) +ᵥ S = S := hdiff
        have hxs : x - g ∈ S := by
          rw [← hstab, mem_vadd_finset]
          exact ⟨s', hs', by change x - (g + s') + s' = x - g; abel⟩
        exact ⟨x - g, hxs, by simp⟩
    exact (QuotientAddGroup.eq_zero_iff g).mpr hg
  · intro h0
    rw [h0, zero_vadd]

private lemma card_addStab_bot {G : Type} [AddCommGroup G] [Fintype G] :
    (subFin (⊥ : AddSubgroup G)).card = 1 := by
  have heq : subFin (⊥ : AddSubgroup G) = ({(0 : G)} : Finset G) := by
    ext x
    rw [mem_subFin, AddSubgroup.mem_bot, mem_singleton]
  rw [heq, card_singleton]

private lemma add_subFin_bot {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) : A + subFin (⊥ : AddSubgroup G) = A := by
  ext x
  simp only [mem_add, mem_subFin]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    have hz0 : z = (0 : G) := (AddSubgroup.mem_bot (G := G)).mp hz
    subst hz0
    simpa using hy
  · intro hx
    exact ⟨x, hx, (0 : G), (⊥ : AddSubgroup G).zero_mem, add_zero x⟩

-- misc-yd's `Finset.addStab` is the same stabilizer, as a finset.
private lemma subFin_addStab {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {S : Finset G} (hS : S.Nonempty) : subFin (addStab S) = S.addStab := by
  ext g
  rw [mem_subFin, mem_addStab_iff, Finset.mem_addStab hS]

/-- **Kneser's theorem** for two summands. If `H` is the stabilizer of `A + B`, then
`|A + H| + |B + H| ≤ |A + B| + |H|`. This is misc-yd's `Finset.add_kneser`. -/
lemma kneser_two {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) :
    (A + subFin (G := G) (addStab (A + B))).card + (B + subFin (G := G) (addStab (A + B))).card ≤
      (A + B).card + (subFin (G := G) (addStab (A + B))).card := by
  rw [subFin_addStab (hA.add hB)]
  exact Finset.add_kneser A B

/-- The sumset `C 0 + ⋯ + C (k - 1)` of a family of finsets. The empty sum is `{0}`. -/
def sumFinset {G : Type} [AddCommMonoid G] [DecidableEq G] :
    ∀ {k : ℕ}, (Fin k → Finset G) → Finset G
  | 0, _ => {0}
  | _ + 1, C => sumFinset (fun i ↦ C i.castSucc) + C (Fin.last _)

/-- A sumset of nonempty finsets is nonempty. -/
lemma sumFinset_nonempty {G : Type} [AddCommMonoid G] [DecidableEq G] :
    ∀ {k : ℕ} (C : Fin k → Finset G), (∀ i, (C i).Nonempty) → (sumFinset C).Nonempty
  | 0, _, _ => ⟨0, mem_singleton_self 0⟩
  | _ + 1, C, hC => (sumFinset_nonempty (fun i ↦ C i.castSucc) (fun i ↦ hC i.castSucc)).add (hC _)

/-- An additive homomorphism maps a sumset to the sumset of the images. -/
lemma image_sumFinset {G H' : Type} [AddCommMonoid G] [AddCommMonoid H'] [DecidableEq G]
    [DecidableEq H'] (φ : G →+ H') : ∀ {k : ℕ} (C : Fin k → Finset G),
      (sumFinset C).image φ = sumFinset (fun i ↦ (C i).image φ)
  | 0, _ => by simp [sumFinset]
  | _ + 1, C => by
      simp only [sumFinset]
      rw [← image_sumFinset φ (fun i ↦ C i.castSucc)]
      ext q
      simp only [mem_image, mem_add]
      constructor
      · rintro ⟨z, ⟨u, hu, v, hv, rfl⟩, rfl⟩
        exact ⟨φ u, ⟨u, hu, rfl⟩, φ v, ⟨v, hv, rfl⟩, (map_add φ u v).symm⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, map_add φ u v⟩

/-- An element lies in the sumset of `C` exactly when it is a sum `∑ i, f i` with each
`f i ∈ C i`. -/
lemma mem_sumFinset_iff {G : Type} [AddCommMonoid G] [DecidableEq G] :
    ∀ {k : ℕ} (C : Fin k → Finset G) (x : G),
      x ∈ sumFinset C ↔ ∃ f : Fin k → G, (∀ i, f i ∈ C i) ∧ ∑ i, f i = x
  | 0, C, x => by
      rw [sumFinset, mem_singleton]
      constructor
      · intro hx; exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp [hx]⟩
      · rintro ⟨_, _, rfl⟩; simp
  | k + 1, C, x => by
      simp only [sumFinset, mem_add]
      constructor
      · rintro ⟨u, hu, v, hv, rfl⟩
        obtain ⟨f0, hf0, rfl⟩ := (mem_sumFinset_iff (fun i ↦ C i.castSucc) u).mp hu
        refine ⟨Fin.snoc f0 v, fun i ↦ ?_, ?_⟩
        · refine Fin.lastCases ?_ ?_ i
          · simp [Fin.snoc_last, hv]
          · intro j; simp [Fin.snoc_castSucc, hf0 j]
        · rw [Fin.sum_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last]
      · rintro ⟨f, hf, rfl⟩
        refine ⟨∑ i : Fin k, f i.castSucc, ?_, f (Fin.last k), hf (Fin.last k), ?_⟩
        · exact (mem_sumFinset_iff (fun i ↦ C i.castSucc) _).mpr
            ⟨fun i ↦ f i.castSucc, fun i ↦ hf _, rfl⟩
        · rw [Fin.sum_univ_castSucc]

private lemma kneser_multi_bot :
    ∀ k : ℕ, 1 ≤ k → ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
      (C : Fin k → Finset G), (∀ i, (C i).Nonempty) →
      addStab (sumFinset C) = ⊥ →
      ∑ i : Fin k, (C i).card ≤ (sumFinset C).card + (k - 1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro G _ _ _ C _ _
    have heq : sumFinset C = {0} + C 0 := rfl
    have h0 : ({0} : Finset G) + C 0 = C 0 := by
      rw [singleton_add, zero_vadd]
    rw [heq, h0]
    simp
  | succ k hk ih =>
    intro G _ _ _ C hC hstab
    let Cprev : Fin k → Finset G := fun i ↦ C i.castSucc
    let Sprev := sumFinset Cprev
    let Clast := C (Fin.last k)
    have hS : sumFinset C = Sprev + Clast := rfl
    have hstab_prev : addStab Sprev = ⊥ := by
      have hle : addStab Sprev ≤ addStab (Sprev + Clast) := by
        rw [add_comm]
        exact addStab_mono_add_left Clast Sprev
      rw [← hS, hstab] at hle
      exact le_bot_iff.mp hle
    have ih' := ih Cprev (fun i ↦ hC i.castSucc) hstab_prev
    have hk2 := kneser_two Sprev Clast (sumFinset_nonempty Cprev (fun i ↦ hC i.castSucc))
      (hC (Fin.last k))
    rw [← hS, hstab, card_addStab_bot, add_subFin_bot, add_subFin_bot] at hk2
    rw [Fin.sum_univ_castSucc]
    dsimp only [Cprev, Clast, Sprev] at ih' hk2 ⊢
    omega

/-- **Kneser's theorem** for `k ≥ 1` summands. If `H` is the stabilizer of
`S = C 0 + ⋯ + C (k - 1)`, then `∑ i, |C i + H| ≤ |S| + (k - 1) |H|`. -/
lemma kneser_multi (k : ℕ) (hk : 1 ≤ k) {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (C : Fin k → Finset G) (hC : ∀ i, (C i).Nonempty) :
    ∑ i : Fin k, (C i + subFin (G := G) (addStab (sumFinset C))).card ≤
      (sumFinset C).card + (k - 1) * (subFin (G := G) (addStab (sumFinset C))).card := by
  let S := sumFinset C
  let H := addStab S
  let φ := QuotientAddGroup.mk' H
  let C' : Fin k → Finset (G ⧸ H) := fun i ↦ (C i).image φ
  have hC' : ∀ i, (C' i).Nonempty := fun i ↦ (hC i).image φ
  have hS' : sumFinset C' = S.image φ := (image_sumFinset φ C).symm
  have hstab' : addStab (sumFinset C') = ⊥ := by
    rw [hS']
    exact addStab_image_quot S
  have hbot := kneser_multi_bot k hk C' hC' hstab'
  rw [hS'] at hbot
  have hS_card : S.card = (S.image φ).card * (subFin H).card := card_of_le_addStab (le_refl H)
  have hsum_card : ∑ i : Fin k, (C i + subFin H).card =
      (∑ i : Fin k, (C' i).card) * (subFin H).card := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact card_add_subFin (C i) H
  rw [hsum_card, hS_card]
  have hmul := Nat.mul_le_mul_right (subFin H).card hbot
  nlinarith

end Kneser

end OpenMathAgents
