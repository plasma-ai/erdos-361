module

public import Erdos361.Certificates.Row6O2.TripleNine
public import Erdos361.UpperBound.Rows.Row6.O2NineFibers
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs

/-! # The depths of the three consecutive order-nine supports

Nesting makes each label's depth the number of supports in which it occurs. Compressing the
supports to these depths preserves their total rank and the labels present in each slot. -/

@[expose] public section

namespace Erdos361.Row6

open scoped Pointwise

open Certificates.Row6O2

/-- Encode a nested order-nine support triple as one of the checked depth distributions. -/
theorem exists_nineDepths (A : Fin 3 → Finset (ZMod 9)) (h₀ : ∀ i, (0 : ZMod 9) ∈ A i)
    (h₁₀ : A 1 ⊆ A 0) (h₂₁ : A 2 ⊆ A 1) (hcard : ∑ i, (A i).card = 10) :
    ∃ ds : List ℕ, ds.length = 8 ∧ ds.sum = 7 ∧ (∀ d ∈ ds, d ≤ 3) ∧
      ∀ (i : Fin 3) (r : ℕ), r ∈ labels (3 :: ds) i.val ↔ r < 9 ∧ (r : ZMod 9) ∈ A i := by
  classical
  let depth (α : ZMod 9) : ℕ :=
    (if α ∈ A 0 then 1 else 0) + (if α ∈ A 1 then 1 else 0) + (if α ∈ A 2 then 1 else 0)
  let D := List.ofFn (fun i : Fin 9 => depth i)
  let ds := List.ofFn (fun i : Fin 8 => depth i.succ)
  have hcons : D = 3 :: ds := by
    unfold D
    rw [List.ofFn_succ]
    change depth (0 : ZMod 9) :: ds = 3 :: ds
    simp only [depth, ite_eq_left (h₀ 0), ite_eq_left (h₀ 1), ite_eq_left (h₀ 2)]
  have hsum : D.sum = 10 := by
    unfold D
    rw [List.sum_ofFn]
    change (∑ α : ZMod 9, depth α) = 10
    simp only [depth, Finset.sum_add_distrib, Finset.sum_boole]
    rw [Fin.sum_univ_three] at hcard
    simpa using hcard
  refine ⟨ds, by simp [ds], by rw [hcons, List.sum_cons] at hsum; omega, ?_, ?_⟩
  · intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    dsimp only [depth]
    split_ifs <;> omega
  · intro i r
    by_cases hr : r < 9
    swap
    · simp [labels, hr]
    have hrD : r < D.length := by simpa [D] using hr
    have hD : D.getD r 0 = depth (r : ZMod 9) := by
      rw [List.getD_eq_getElem _ _ hrD]
      unfold D
      rw [List.getElem_ofFn]
      exact congrArg depth (ZMod.natCast_zmod_val (show ZMod 9 from ⟨r, hr⟩)).symm
    rw [← hcons]
    simp only [labels, List.mem_filter, List.mem_range, decide_eq_true_eq, hD, hr, true_and]
    let α := (r : ZMod 9)
    change i.val < depth α ↔ α ∈ A i
    by_cases hC : α ∈ A 2
    · have hB := h₂₁ hC
      have hA := h₁₀ hB
      fin_cases i <;> simp [depth, hA, hB, hC]
    by_cases hB : α ∈ A 1
    · have hA := h₁₀ hB
      fin_cases i <;> simp [depth, hA, hB, hC]
    by_cases hA : α ∈ A 0 <;> fin_cases i <;> simp [depth, hA, hB, hC]

/-- The finite check supplies the hitting words for every admissible order-nine support triple. -/
theorem nineWordHit_of_supports {A : Fin 3 → Finset (ZMod 9)} {b : ZMod 9}
    (hb : b.val = 3 ∨ b.val = 6) (h₀ : ∀ i, (0 : ZMod 9) ∈ A i)
    (h₁₀ : A 1 ⊆ A 0) (h₂₁ : A 2 ⊆ A 1) (hcard : ∑ i, (A i).card = 10)
    (hC : ∃ α ∈ A 2, α ≠ 0) (hno : b ∉ A 0 + A 1 + A 2) : nineWordHit A b := by
  classical
  obtain ⟨ds, hlen, hsum, hdepth, hmem⟩ := exists_nineDepths A h₀ h₁₀ h₂₁ hcard
  let L (i : Fin 3) := labels (3 :: ds) i.val
  have hmem' {i : Fin 3} {r : ℕ} (hr : r ∈ L i) := (hmem i r).mp hr
  have hcast {x : ℕ} (hx : x % 9 = b.val) : (x : ZMod 9) = b := by
    rw [← ZMod.natCast_mod x 9, hx, ZMod.natCast_zmod_val]
  have hInj {x y : ℕ} (hx : x < 9) (hy : y < 9) (h : (x : ZMod 9) = y) : x = y := by
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using congrArg ZMod.val h
  have hthird : (L 2).any (· != 0) = true := by
    obtain ⟨α, hα, hα₀⟩ := hC
    refine List.any_eq_true.mpr ⟨α.val, (hmem 2 _).mpr ⟨ZMod.val_lt α, by simpa using hα⟩, ?_⟩
    apply bne_iff_ne.mpr
    intro hα'
    exact hα₀ (by rw [← ZMod.natCast_zmod_val α, hα', Nat.cast_zero])
  let reaches := (L 0).any fun x => (L 1).any fun y => (L 2).any fun z => (x + y + z) % 9 == b.val
  have hreach : reaches = false := by
    cases h : reaches
    · rfl
    · exfalso
      obtain ⟨x, hx, hy⟩ := List.any_eq_true.mp h
      obtain ⟨y, hy, hz⟩ := List.any_eq_true.mp hy
      obtain ⟨z, hz, hxyz⟩ := List.any_eq_true.mp hz
      have heq : (x : ZMod 9) + y + z = b := by
        simpa only [Nat.cast_add] using hcast (beq_iff_eq.mp hxyz)
      exact hno (Finset.mem_add.mpr ⟨(x : ZMod 9) + y,
        Finset.mem_add.mpr ⟨x, (hmem' hx).2, y, (hmem' hy).2, rfl⟩, z, (hmem' hz).2, heq⟩)
  let mixedPair := (L 0).any fun x => (L 0).any fun y => (x != y) && ((x + y) % 9 == b.val)
  let mixedTriple := (L 1).any fun x => (L 1).any fun y => (L 1).any fun z =>
    ((x != y) || (x != z)) && ((x + y + z) % 9 == b.val)
  let dP := (L 0).filter fun x => (2 * x) % 9 == b.val
  let dT := (L 1).filter fun x => (3 * x) % 9 == b.val
  have htest := twoWords_of_rank hlen hsum hdepth hb
  change (!((L 2).any (· != 0)) || reaches || mixedPair || mixedTriple || decide (2 ≤ dP.length + dT.length)) =
    true at htest
  have hcases : mixedPair = true ∨ mixedTriple = true ∨ 2 ≤ dP.length + dT.length := by
    simpa only [hthird, hreach, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq,
      or_assoc] using htest
  rcases hcases with hP | hT | hD
  · obtain ⟨x, hx, hy⟩ := List.any_eq_true.mp hP
    obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp hy
    obtain ⟨hne, heq⟩ := (Bool.and_eq_true _ _).mp hxy
    have hx' := hmem' hx
    have hy' := hmem' hy
    exact Or.inl ⟨x, hx'.2, y, hy'.2, fun h => (bne_iff_ne.mp hne) (hInj hx'.1 hy'.1 h),
      by simpa only [Nat.cast_add] using hcast (beq_iff_eq.mp heq)⟩
  · obtain ⟨x, hx, hy⟩ := List.any_eq_true.mp hT
    obtain ⟨y, hy, hz⟩ := List.any_eq_true.mp hy
    obtain ⟨z, hz, hxyz⟩ := List.any_eq_true.mp hz
    obtain ⟨hne, heq⟩ := (Bool.and_eq_true _ _).mp hxyz
    have hx' := hmem' hx
    have hy' := hmem' hy
    have hz' := hmem' hz
    refine Or.inr (Or.inl ⟨x, hx'.2, y, hy'.2, z, hz'.2, ?_, ?_⟩)
    · rintro ⟨hxy, hxz⟩
      rcases Bool.or_eq_true_iff.mp hne with hxy' | hxz'
      · exact (bne_iff_ne.mp hxy') (hInj hx'.1 hy'.1 hxy)
      · exact (bne_iff_ne.mp hxz') (hInj hx'.1 hz'.1 hxz)
    · simpa only [Nat.cast_add] using hcast (beq_iff_eq.mp heq)
  · let D := (dP.map fun r => ((0 : Fin 3), r)) ++ (dT.map fun r => ((1 : Fin 3), r))
    have hN (i : Fin 3) : (L i).Nodup := List.Nodup.filter _ List.nodup_range
    have hDN : D.Nodup := by
      apply List.Nodup.append ((List.Nodup.filter _ (hN 0)).map (fun _ _ h => congrArg Prod.snd h))
        ((List.Nodup.filter _ (hN 1)).map (fun _ _ h => congrArg Prod.snd h))
      intro x hx hy
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨r', -, hrr⟩ := List.mem_map.mp hy
      have := congrArg Prod.fst hrr
      exact (by decide : (1 : Fin 3) ≠ 0) this
    have hDl : 1 < D.toFinset.card := by
      rw [List.toFinset_card_of_nodup hDN]
      simpa only [D, List.length_append, List.length_map] using Nat.lt_of_succ_le hD
    obtain ⟨⟨i, x⟩, hx, ⟨j, y⟩, hy, hne⟩ := Finset.one_lt_card.mp hDl
    have hdiag (p : Fin 3 × ℕ) (hp : p ∈ D.toFinset) :
        p.2 < 9 ∧ (p.2 : ZMod 9) ∈ A p.1 ∧ nineDiagonal p.1 p.2 b := by
      rcases List.mem_append.mp (List.mem_toFinset.mp hp) with hp | hp
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
        obtain ⟨hrL, hrEq⟩ := List.mem_filter.mp hr
        obtain ⟨hr₀, hrA⟩ := hmem' hrL
        refine ⟨hr₀, hrA, Or.inl ⟨rfl, ?_⟩⟩
        simpa [two_mul] using hcast (beq_iff_eq.mp hrEq)
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
        obtain ⟨hrL, hrEq⟩ := List.mem_filter.mp hr
        obtain ⟨hr₀, hrA⟩ := hmem' hrL
        refine ⟨hr₀, hrA, Or.inr ⟨rfl, ?_⟩⟩
        have heq := hcast (beq_iff_eq.mp hrEq)
        rw [show 3 * r = r + r + r by omega] at heq
        simpa only [Nat.cast_add] using heq
    obtain ⟨hx₁, hxA, hxD⟩ := hdiag (i, x) hx
    obtain ⟨hy₁, hyA, hyD⟩ := hdiag (j, y) hy
    refine Or.inr (Or.inr ⟨i, j, x, y, hxA, hyA, ?_, hxD, hyD⟩)
    intro h
    exact hne (Prod.ext (congrArg Sigma.fst h) (hInj hx₁ hy₁ (eq_of_heq (Sigma.mk.inj h).2)))

end Erdos361.Row6
