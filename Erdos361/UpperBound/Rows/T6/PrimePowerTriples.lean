module

public import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-! # Tripled cores at orders nine and twenty-seven -/

@[expose] public section

open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361

private def residueThree {m : ℕ} (x : ZMod (3 * m)) : Fin 3 :=
  ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩

private noncomputable def residueSlice {m : ℕ} (Q : Finset (ZMod (3 * m))) (r : Fin 3) :
    Finset (ZMod (3 * m)) := Q.filter (fun x => residueThree x = r)

private noncomputable def sliceCoords {m : ℕ} (Q : Finset (ZMod (3 * m))) (r : Fin 3) :
    Finset (ZMod m) := (residueSlice Q r).image (fun x => ((x.val / 3 : ℕ) : ZMod m))

private theorem div_rep {m : ℕ} {x : ZMod (3 * m)} {r : Fin 3} (hr : residueThree x = r) :
    3 * (x.val / 3) + r.val = x.val := by
  have hmod : x.val % 3 = r.val := congrArg Fin.val hr
  rw [← hmod, Nat.div_add_mod]

private theorem sliceCoords_card {m : ℕ} [NeZero m] (Q : Finset (ZMod (3 * m))) (r : Fin 3) :
    (sliceCoords Q r).card = (residueSlice Q r).card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  change ((x.val / 3 : ℕ) : ZMod m) = ((y.val / 3 : ℕ) : ZMod m) at hxy
  have hxq : x.val / 3 < m := by have := x.val_lt; omega
  have hyq : y.val / 3 < m := by have := y.val_lt; omega
  have hq := congrArg ZMod.val hxy
  rw [ZMod.val_natCast_of_lt hxq, ZMod.val_natCast_of_lt hyq] at hq
  have h₁ := div_rep (Finset.mem_filter.mp hx).2
  have h₂ := div_rep (Finset.mem_filter.mp hy).2
  exact ZMod.val_injective _ (by omega)

private theorem sliceCoords_omit {m n : ℕ} [NeZero m] (Q : Finset (ZMod (3 * m)))
    (r : Fin 3) (hn : 3 ∣ n) (hmiss : (n : ZMod (3 * m)) ∉ Q + Q + Q) :
    ((n / 3 : ℕ) : ZMod m) - r.val ∉ sliceCoords Q r + sliceCoords Q r + sliceCoords Q r := by
  intro h
  obtain ⟨xy, hxy, z', hz', hxyz⟩ := Finset.mem_add.mp h
  obtain ⟨x', hx', y', hy', hxy'⟩ := Finset.mem_add.mp hxy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
  obtain ⟨hxQ, hxr⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyQ, hyr⟩ := Finset.mem_filter.mp hy
  obtain ⟨hzQ, hzr⟩ := Finset.mem_filter.mp hz
  rw [← hxy'] at hxyz
  have hcoord : ((x.val / 3 + y.val / 3 + z.val / 3 + r.val : ℕ) : ZMod m) =
      ((n / 3 : ℕ) : ZMod m) := by
    push_cast
    exact eq_sub_iff_add_eq.mp hxyz
  have hmod := ((ZMod.natCast_eq_natCast_iff _ _ _).mp hcoord).mul_left' 3
  have hxv := div_rep hxr
  have hyv := div_rep hyr
  have hzv := div_rep hzr
  rw [show 3 * (x.val / 3 + y.val / 3 + z.val / 3 + r.val) = x.val + y.val + z.val by omega,
    Nat.mul_div_cancel' hn] at hmod
  have hsum := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  push_cast at hsum
  simp only [ZMod.natCast_zmod_val] at hsum
  exact hmiss (hsum ▸ Finset.mem_add.mpr ⟨_, Finset.mem_add.mpr ⟨_, hxQ, _, hyQ, rfl⟩, _, hzQ, rfl⟩)

private theorem card_le_slices {m k l : ℕ} (Q : Finset (ZMod (3 * m))) (r : Fin 3)
    (hregular : ∀ s, (residueSlice Q s).card ≤ k) (hshort : (residueSlice Q r).card ≤ l) :
    Q.card ≤ 2 * k + l := by
  have hsum : Q.card = ∑ s : Fin 3, (residueSlice Q s).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [hsum, ← Finset.sum_erase_add _ _ (Finset.mem_univ r)]
  have hrest := Finset.sum_le_sum (s := Finset.univ.erase r) (fun s _ => hregular s)
  simpa [Finset.card_erase_of_mem (Finset.mem_univ r), nsmul_eq_mul] using add_le_add hrest hshort

/-- If a triple sumset in `ZMod 9` misses a residue, its input has at most three elements. -/
theorem card_le_three_of_triple_omits_order9 (D : Finset (ZMod 9)) {b : ZMod 9}
    (hmiss : b ∉ D + D + D) : D.card ≤ 3 := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · simp
  have hword : b ∉ sumFinset (fun _ : Fin 3 => D) := by
    change b ∉ 0 + D + D + D
    simpa using hmiss
  obtain ⟨e, he, he0, _, _, _, hrank, hcard⟩ :=
    Shared.kneserZModQuotient 9 3 (fun _ => D) (by decide) (fun _ => hD)
  let E := D.image (ZMod.cast : ZMod 9 → ZMod e)
  have hE : 0 < E.card := Finset.card_pos.mpr (hD.image _)
  have hsize : D.card * e ≤ E.card * 9 := hcard 0
  have hthree : 3 * E.card ≤ e + 1 := by
    have h := hrank b hword
    change (∑ _ : Fin 3, E.card) + 2 ≤ e + 3 at h
    simp at h
    omega
  have he9 : e ≤ 9 := Nat.le_of_dvd (by decide) he
  interval_cases e <;> omega

private theorem empty_diagonal_slice_order9 (Q : Finset (ZMod 9)) {n : ℕ}
    (hn : 3 ∣ n) (hmiss : (n : ZMod 9) ∉ Q + Q + Q) :
    (residueSlice (m := 3) Q ⟨n / 3 % 3, Nat.mod_lt _ (by decide)⟩).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hxQ, hxr⟩ := Finset.mem_filter.mp hx
  have hmod : x.val ≡ n / 3 [MOD 3] := congrArg Fin.val hxr
  have hmod9 := hmod.mul_left' 3
  rw [Nat.mul_div_cancel' hn] at hmod9
  have hsum : ((3 * x.val : ℕ) : ZMod 9) = n := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod9
  push_cast at hsum
  rw [ZMod.natCast_zmod_val] at hsum
  have hsum' : x + x + x = (n : ZMod 9) := by linear_combination hsum
  exact hmiss (hsum' ▸ Finset.mem_add.mpr ⟨_, Finset.mem_add.mpr ⟨_, hxQ, _, hxQ, rfl⟩, _, hxQ, rfl⟩)

/-- A triple sumset in order nine missing a target divisible by three has at most two inputs. -/
theorem card_le_two_of_triple_omits_order9 (Q : Finset (ZMod 9)) {n : ℕ}
    (hn : 3 ∣ n) (hmiss : (n : ZMod 9) ∉ Q + Q + Q) : Q.card ≤ 2 := by
  have hregular (r : Fin 3) : (residueSlice (m := 3) Q r).card ≤ 1 := by
    let D := sliceCoords (m := 3) Q r
    have hm := sliceCoords_omit (m := 3) Q r hn hmiss
    change _ ∉ D + D + D at hm
    rw [← sliceCoords_card]
    change D.card ≤ 1
    by_cases hD : D.Nonempty
    · have h₂ := ZMod.cauchy_davenport (by decide : Nat.Prime 3) hD hD
      have h₃ := ZMod.cauchy_davenport (by decide : Nat.Prime 3) (hD.add hD) hD
      have hlt := Finset.card_lt_univ_of_notMem hm
      rw [ZMod.card] at hlt
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hD]
  exact (card_le_slices (m := 3) Q ⟨n / 3 % 3, Nat.mod_lt _ (by decide)⟩ hregular
    (empty_diagonal_slice_order9 Q hn hmiss).le).trans (by decide)

/-- The three-label core at order nine hits every target divisible by three. -/
theorem no_order9_core (Q : Finset (ZMod 9)) {n : ℕ} (hn : 3 ∣ n) (hQ : 3 ≤ Q.card) :
    (n : ZMod 9) ∈ Q + Q + Q := by
  by_contra hmiss
  have := card_le_two_of_triple_omits_order9 Q hn hmiss
  omega

/-- The nine-label core at order twenty-seven hits every target divisible by three. -/
theorem no_order27_core (Q : Finset (ZMod 27)) {n : ℕ} (hn : 3 ∣ n) (hQ : 9 ≤ Q.card) :
    (n : ZMod 27) ∈ Q + Q + Q := by
  by_contra hmiss
  let r : Fin 3 := ⟨n / 3 % 3, Nat.mod_lt _ (by decide)⟩
  have hregular (s : Fin 3) : (residueSlice (m := 9) Q s).card ≤ 3 := by
    rw [← sliceCoords_card]
    exact card_le_three_of_triple_omits_order9 _ (sliceCoords_omit (m := 9) Q s hn hmiss)
  have hshort : (residueSlice (m := 9) Q r).card ≤ 2 := by
    rw [← sliceCoords_card]
    let b : ZMod 9 := ((n / 3 : ℕ) : ZMod 9) - r.val
    have hcast : (b.cast : ZMod 3) = 0 := by
      let f := ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)
      change f b = 0
      dsimp only [b]
      rw [map_sub, map_natCast, map_natCast]
      change (((n / 3 : ℕ) : ZMod 3) - ((n / 3 % 3 : ℕ) : ZMod 3)) = 0
      rw [ZMod.natCast_mod, sub_self]
    have hdvd : 3 ∣ b.val := by
      rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hcast
      exact hcast
    apply card_le_two_of_triple_omits_order9 _ hdvd
    rw [ZMod.natCast_zmod_val]
    exact sliceCoords_omit (m := 9) Q r hn hmiss
  have h := card_le_slices (m := 9) Q r hregular hshort
  omega

end Erdos361
