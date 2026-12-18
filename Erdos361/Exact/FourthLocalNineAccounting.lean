module

public import Erdos361.Reciprocal.Lower
public import Mathlib.Data.Nat.ModEq

/-! # Counting the two classes modulo nine at seven thirtieths -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A progression of step nine occupies at most one site in each
block of nine positions above the threshold. -/
theorem fourth_local_nine_accounting {n N u : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (hN : N = 7 * (n / 30) ∨ N = 7 * (n / 30) - 1) (hd : 420 ∣ n)
    (hclass : ∀ x ∈ A, 9 ∣ x ∨ x ≡ u [MOD 9]) :
    A.card + (multiplesInInterval N 9 \ A).card ≤ n / 30 +
      (A.filter (fun x => ¬ 9 ∣ x ∧ x ≤ n / 6)).card := by
  let E := A.filter (fun x => ¬ 9 ∣ x ∧ x ≤ n / 6)
  let T := A.filter (fun x => ¬ 9 ∣ x ∧ n / 6 < x)
  let f (x : ℕ) := (x - n / 6 + 8) / 9
  have hmaps : Set.MapsTo f T (Finset.Icc 1 ((N - n / 6 + 8) / 9)) := by
    intro x hx
    obtain ⟨hxA, _, hxlo⟩ := Finset.mem_filter.mp hx
    have hxhi := (Finset.mem_Icc.mp (hA hxA)).2
    unfold f
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : Set.InjOn f T := by
    intro x hx y hy he
    obtain ⟨hxA, hx9, hxlo⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyA, hy9, hylo⟩ := Finset.mem_filter.mp hy
    have hxmod : x % 9 = u % 9 := (hclass x hxA).resolve_left hx9
    have hymod : y % 9 = u % 9 := (hclass y hyA).resolve_left hy9
    unfold f at he
    omega
  have ht := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Nat.card_Icc] at ht
  have hsub : A ⊆ (multiplesInInterval N 9 ∩ A) ∪ (E ∪ T) := by
    intro x hx
    by_cases h : 9 ∣ x
    · obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp (hA hx)
      exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr
        ⟨x / 9, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.mul_div_cancel' h⟩, hx⟩)
    apply Finset.mem_union_right
    rcases le_or_gt x (n / 6) with hl | hr
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h, hl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h, hr⟩)
  have hcount := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have := Finset.card_union_le E T
  have hm := Finset.card_sdiff_add_card_inter (multiplesInInterval N 9) A
  rw [multiplesInInterval_card N (by decide)] at hm
  change A.card + _ ≤ n / 30 + E.card
  omega

end Erdos361.Reciprocal
