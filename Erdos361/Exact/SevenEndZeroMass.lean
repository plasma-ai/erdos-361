module

public import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Shared.Lev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Mass outside the saturated classes at eleven twenty-fourths -/

@[expose] public section

open Filter Finset
open scoped Pointwise

namespace Erdos361.Reciprocal

/-- Reflection leaves one exceptional label. Its double is the target,
so two copies of its mass fit in the holes of the zero class. -/
theorem seven_end_mass {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {e : ℕ} [NeZero e] {b : ZMod e} {C : Finset (ZMod e)} {μ lam : ZMod e → ℝ}
    (hP : StandingProfile U S P a) (hL : LabelProfile U S (11 / 24) e μ lam)
    (hc : 0 ∈ C) (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (htgt : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (htail : ∀ c ∈ C, LabelTail U S e c (11 / 24)) :
    (e : ℝ) * P (11 / 24) ≤ (∑ r ∈ C.erase 0, μ r) + (11 / 24 + μ 0) / 2 := by
  let D := C.image (fun c => b - c)
  have hd : Disjoint C D := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨c, h, rfl⟩ := mem_image.mp hx'
    exact hmiss (by simpa using add_mem_add hx h)
  have hD : D.card = C.card := card_image_of_injective _ (fun _ _ h => sub_right_inj.mp h)
  have hone : (univ \ (C ∪ D)).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card, card_union_of_disjoint hd]
    omega
  obtain ⟨z, hz⟩ := card_eq_one.mp hone
  have hmem (x : ZMod e) : x = z ↔ x ∉ C ∧ x ∉ D := by
    rw [← mem_singleton, ← hz]
    simp
  have heq : b - z = z := by
    obtain ⟨hzC, hzD⟩ := (hmem z).mp rfl
    refine (hmem _).mpr ⟨fun h => hzD (mem_image.mpr ⟨b - z, h, by simp⟩), ?_⟩
    intro h
    obtain ⟨c, hc', hcz⟩ := mem_image.mp h
    exact hzC ((sub_right_inj.mp hcz) ▸ hc')
  have hzero : ∑ r ∈ D, μ r = 0 := by
    apply sum_eq_zero
    intro x hx
    obtain ⟨c, h, rfl⟩ := mem_image.mp hx
    exact labelMass_zero_of_complementTail hP (by norm_num) (by norm_num) (by norm_num)
      htgt hL (htail c h)
  have hbound : μ 0 + 2 * μ z ≤ 11 / 24 := by
    by_cases hpos : 0 < μ z
    · have hcost : LabelCost U S e (b - ∑ _ : Fin 2, z) 0 := by
        rw [Fin.sum_univ_two, ← sub_sub, heq, sub_self]
        exact labelCost_zero e
      have h := labelDeficitRow Shared.sumsetGrowth hP hL (by norm_num) (NeZero.pos e)
        htgt (by decide : 1 ≤ 2) (fun _ => z) (fun _ => hpos) (by norm_num) hcost (htail 0 hc)
      norm_num [Fin.sum_univ_two] at h
      linarith
    · have ha : 0 ≤ a := ge_of_tendsto hP.scale (Eventually.of_forall fun _ =>
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have h := labelMass_le_width (NeZero.pos e) hP (by norm_num) hL 0
      exact (show μ 0 + 2 * μ z ≤ μ 0 by linarith).trans
        (h.trans (max_le (by norm_num) (by linarith)))
  rw [← sum_labelMass hP.toIsProfile hL, ← sum_sdiff (subset_univ (C ∪ D)), hz,
    sum_singleton, sum_union hd, hzero, ← sum_erase_add C μ hc]
  linarith

end Erdos361.Reciprocal
