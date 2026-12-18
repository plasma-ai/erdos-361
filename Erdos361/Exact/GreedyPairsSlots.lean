module

public import Erdos361.Reciprocal.Definitions
import Erdos361.Exact.OuterPairs

/-! # Exact count of occupied complementary pairs -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Each occupied pair contributes one term, including the midpoint when present. -/
theorem occupied_pairs_card {A : Finset ℕ} {n E : ℕ} (hE : 2 * E + 1 ≤ n)
    (hA : A ⊆ Finset.Icc 1 (n - E - 1)) (ha : Avoids A n) :
    (A ∩ Finset.Icc 1 E).card +
      ((Finset.Ioc E (n / 2)).filter (fun y => y ∈ A ∨ n - y ∈ A)).card = A.card := by
  let T := A \ Finset.Icc 1 E
  let P := Finset.Ioc E (n / 2)
  let slot (x : ℕ) := min x (n - x)
  have hsub : P.filter (fun y => y ∈ A ∨ n - y ∈ A) ⊆ T.image slot := by
    intro y hy
    obtain ⟨hyP, hyA⟩ := Finset.mem_filter.mp hy
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hyP
    apply Finset.mem_image.mpr
    rcases hyA with h | h
    · exact ⟨y, Finset.mem_sdiff.mpr ⟨h, by rw [Finset.mem_Icc]; omega⟩, by unfold slot; omega⟩
    · exact ⟨n - y, Finset.mem_sdiff.mpr ⟨h, by rw [Finset.mem_Icc]; omega⟩, by unfold slot; omega⟩
  have hbound := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hcount : T.card + (A ∩ Finset.Icc 1 E).card = A.card :=
    Finset.card_sdiff_add_card_inter _ _
  have hslots := P.card_filter_add_card_filter_not (fun y => y ∈ A ∨ n - y ∈ A)
  simp only [P, not_or, Nat.card_Ioc] at hslots
  have hempty := outer_pairs hE hA ha
  unfold P at hbound
  omega

end Erdos361.Reciprocal
