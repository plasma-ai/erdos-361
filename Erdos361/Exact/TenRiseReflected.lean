module

public import Erdos361.Exact.TenRiseReflectedSplit
import Erdos361.Exact.TenHighCount
import Erdos361.Exact.TenHighLeft
import Erdos361.Exact.TenHighRight
import all Erdos361.Exact.TenHighTransfer
import Erdos361.Exact.TenSplit
import Mathlib.Tactic.Linarith

/-!
# The reflected order-ten count below three tenths

The complements of the extra terms beyond 77t are missing sites
on the upper side of band three. They must also lie beyond the
sums supplied by the upper sides of bands one and two. Charging
both inequalities recovers the same bound as at 77t.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

variable {A : Finset ℕ} {t N D : ℕ}

/-- The complement of any term above 77t cannot be a sum from
the lower half, including a singleton. -/
private theorem ten_rise_missing (hA : A ⊆ Icc 1 (110 * t - N - 1))
    (ha : Avoids A (110 * t)) {x : ℕ} (hx : x ∈ A \ Icc 1 (77 * t)) :
    N < 110 * t - x ∧ 110 * t - x < 33 * t ∧ ¬ tenHighSum A t (110 * t - x) := by
  obtain ⟨hxA, hx'⟩ := mem_sdiff.mp hx
  have := mem_Icc.mp (hA hxA)
  rw [mem_Icc] at hx'
  refine ⟨by omega, by omega, ?_⟩
  rintro ⟨S, hS, hsmall, hsum⟩
  have hn : x ∉ S := by intro h; have := hsmall _ h; omega
  apply ha (insert x S) (mem_powerset.mpr (insert_subset hxA hS))
  rw [sum_insert hn, hsum]
  omega

/-- Count the omitted complements together with the selected
third-band terms. -/
private theorem ten_rise_capacity (hA : A ⊆ Icc 1 (110 * t - N - 1))
    (ha : Avoids A (110 * t)) (hN : 32 * t ≤ N) (ht : 0 < t) :
    tenHighB A t D 3 + 1 + (A \ Icc 1 (77 * t)).card ≤ (tenHighG A t D : ℤ) := by
  let E := A \ Icc 1 (77 * t)
  let f := fun x => 110 * t - x
  have hinj : Set.InjOn f E := by
    intro x hx y hy he
    have := ten_rise_missing hA ha hx
    have := ten_rise_missing hA ha hy
    unfold f at he
    omega
  have hdis : Disjoint (tenHighHi A t D 3) (E.image f) := by
    rw [disjoint_left]
    intro y hy hy'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy'
    obtain ⟨_, _, hmiss⟩ := ten_rise_missing hA ha hx
    exact hmiss ⟨{f x}, singleton_subset_iff.mpr (mem_inter.mp hy).1,
      by simpa only [mem_singleton, forall_eq] using
        (show f x ≤ 55 * t by have := ten_rise_missing hA ha hx; unfold f; omega),
      sum_singleton _ _⟩
  have hsub : tenHighHi A t D 3 ∪ E.image f ⊆
      Ioc (30 * t + t / 2) (33 * t - 1) ∪ (A ∩ Icc (33 * t) (33 * t + D)) := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · simp only [tenHighHi, mem_inter, mem_Ioc] at hx
      simp only [mem_union, mem_Ioc, mem_inter, mem_Icc, hx.1, true_and]
      omega
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      have := ten_rise_missing hA ha hy
      apply mem_union_left
      unfold f
      exact mem_Ioc.mpr (by omega)
  have hcount := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_union_of_disjoint hdis, card_image_of_injOn hinj, Nat.card_Ioc] at hcount
  unfold tenHighB tenHighG
  unfold E at hcount
  omega

/-- Every extra complement lies strictly to the right of the sums
from bands one and two, whether or not those sums reach 33t. -/
private theorem ten_rise_transfer {S : Finset ℕ} {p : ℕ}
    (hA : A ⊆ Icc 1 (110 * t - N - 1)) (ha : Avoids A (110 * t))
    (hN : 32 * t ≤ N) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D)
    (hs : S ⊆ A ∩ Icc 1 D) (hp : p = ∑ x ∈ S, x) (hu : p ≤ 3 * D)
    (hsize : ∀ j ∈ Icc 1 4, j * t ≤ (tenHighHi A t D j).card + t / 2 + 20 * D) :
    tenHighB A t D 1 + tenHighB A t D 2 + ↑p + 1 + (A \ Icc 1 (77 * t)).card ≤
      (tenHighG A t D : ℤ) := by
  rcases (A \ Icc 1 (77 * t)).eq_empty_or_nonempty with he | he
  · rw [he, card_empty, Nat.cast_zero, add_zero]
    exact high_third_transfer ha hD ht hH hs hp hu hsize
  let u := 30 * t + 2 * (t / 2) + (tenHighHi A t D 1).card + (tenHighHi A t D 2).card + p
  have hsub : A \ Icc 1 (77 * t) ⊆ Ioc (77 * t) (110 * t - u - 1) := by
    intro x hx
    obtain ⟨hl, hr, hmiss⟩ := ten_rise_missing hA ha hx
    refine mem_Ioc.mpr ⟨by omega, ?_⟩
    by_contra! h
    have h₁ := hsize 1 (by simp)
    have h₂ := hsize 2 (by simp)
    unfold u at h
    apply hmiss
    by_cases hm : 110 * t - x + D ≤ 33 * t
    · exact ten_high_dense hD ht hH (j := 3) (by decide) (by decide) (by omega) hm
    exact high_pair_sum (hs.trans inter_subset_left)
      (fun y hy => by have := mem_Icc.mp (mem_inter.mp (hs hy)).2; omega)
      (X := tenHighHi A t D 1) (Y := tenHighHi A t D 2)
      (a := 10 * t + t / 2) (b := 20 * t + t / 2) (U := 11 * t + D) (V := 22 * t + D)
      Subset.rfl Subset.rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hcount := card_le_card hsub
  rw [Nat.card_Ioc] at hcount
  have := card_pos.mpr he
  unfold tenHighB
  unfold u at hcount
  omega

/-- The extra terms cancel in the same weighted upper-side count. -/
private theorem ten_rise_count {a b c d : ℤ} {e g h p q : ℕ}
    (he : 2 * e ≤ p + 1)
    (h₂₂₃₃ : 2 * b + 2 * c + p ≤ 1) (h₁₂₃₄ : a + b + c + d + p ≤ -1)
    (h₁₃ : a + c + p ≤ d + h) (h₃ : c + 1 + q ≤ (g : ℤ))
    (h₁₂ : a + b + p + 1 + q ≤ (g : ℤ)) :
    a + b + c + e + 2 + q ≤ (g : ℤ) + h := by
  have hb : 10 * (a + b + c + q) + 11 * p + 11 ≤ 10 * (g : ℤ) + 2 * h := by
    linarith only [h₂₂₃₃, h₁₂₃₄, h₁₃, h₃, h₁₂]
  omega

/-- The reflected count is constant once the first band is dense
and the prefix cutoff is at least 32t. -/
theorem ten_rise_high (hA : A ⊆ Icc 1 (110 * t - N - 1)) (ha : Avoids A (110 * t))
    (hsize : 28 * t ≤ A.card) (hN : 32 * t ≤ N) (hD : 1200 ≤ D)
    (ht : 1000000 * D ≤ t) (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D) :
    A.card ≤ 28 * t + 1 := by
  obtain ⟨hlo, hhi, hcount⟩ := ten_rise_split hA ha hsize hN hD ht hH
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := ten_high_left ha hD ht hH hlo
  have hl := ten_high_count_left h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨S, hs, he, hu⟩ := ten_prefix (show A ∩ Icc 1 D ⊆ Icc 1 D from inter_subset_right)
  obtain ⟨hr₁, hr₂⟩ := ten_high_right ha hD ht hs rfl hu hhi
  have hr₃ := high_fourth_transfer ha hD ht hH hs rfl hu hhi
  have hr₄ := ten_rise_capacity (D := D) hA ha hN (by omega)
  have hr₅ := ten_rise_transfer hA ha hN hD ht hH hs rfl hu hhi
  have hr := ten_rise_count he hr₁ hr₂ hr₃ hr₄ hr₅
  unfold tenHighA at hl
  unfold tenHighB at hr
  omega

end Erdos361.Reciprocal
