module

public import Erdos361.Exact.OuterPairs
import Mathlib.Data.Finset.Max

/-!
# Splitting the complementary prefix

The last x sites of the prefix are charged below W. All charges
for the lower boundary lie at or above W, including a possible
charge for a missing midpoint.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Charge the prefix against the two disjoint ranges of empty pairs. -/
theorem band_high_split {A : Finset ℕ} {n N h S T W : ℕ}
    (heven : n = 2 * h) (hW : N < W) (hh : W ≤ h) (hT : T + S ≤ N)
    (hA : A ⊆ Finset.Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hlow : ∀ x, x = 0 ∨ x ∈ A → x ≤ S →
      (A ∩ Finset.Ioc (N - x) N).card ≤
        ((Finset.Ioo N W).filter (fun y => y ∉ A ∧ n - y ∉ A)).card)
    (hmiddle : ∀ V, N - S ≤ V → V ≤ N →
      (A ∩ Finset.Ioc S V).card ≤ V - T + 1 +
        ((Finset.Icc W h).filter (fun y => y ∉ A ∧ n - y ∉ A)).card) :
    A.card ≤ h - T + 1 := by
  let E := A ∩ Finset.Icc 1 S
  obtain ⟨x, hx, hsmall, he⟩ : ∃ x, (x = 0 ∨ x ∈ A) ∧ x ≤ S ∧ E.card ≤ x := by
    by_cases h : E.Nonempty
    · have hx := Finset.mem_inter.mp (Finset.max'_mem E h)
      refine ⟨E.max' h, Or.inr hx.1, (Finset.mem_Icc.mp hx.2).2, ?_⟩
      have hsub : E ⊆ Finset.Icc 1 (E.max' h) := fun y hy =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_inter.mp hy).2).1,
          Finset.le_max' _ y hy⟩
      simpa [Nat.card_Icc] using Finset.card_le_card hsub
    · exact ⟨0, Or.inl rfl, by omega, by simp [Finset.not_nonempty_iff_eq_empty.mp h]⟩
  have hprefix : A ∩ Finset.Icc 1 N ⊆
      (E ∪ (A ∩ Finset.Ioc S (N - x))) ∪ (A ∩ Finset.Ioc (N - x) N) := by
    intro y hy
    obtain ⟨hyA, hyI⟩ := Finset.mem_inter.mp hy
    obtain ⟨hy1, hyN⟩ := Finset.mem_Icc.mp hyI
    rcases le_or_gt y (N - x) with h | h
    · apply Finset.mem_union_left
      rcases le_or_gt y S with hs | hs
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hyA, Finset.mem_Icc.mpr ⟨hy1, hs⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hyA, Finset.mem_Ioc.mpr ⟨hs, h⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hyA, Finset.mem_Ioc.mpr ⟨h, hyN⟩⟩)
  have hcount := (Finset.card_le_card hprefix).trans (Finset.card_union_le _ _)
  have hcount' := Finset.card_union_le E (A ∩ Finset.Ioc S (N - x))
  let empty := fun y => y ∉ A ∧ n - y ∉ A
  let L := (Finset.Ioo N W).filter empty
  let R := (Finset.Icc W h).filter empty
  have hd : Disjoint L R := by
    refine Finset.disjoint_left.mpr fun y hy hy' => ?_
    exact (Finset.mem_Ioo.mp (Finset.mem_filter.mp hy).1).2.not_ge
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hy').1).1
  have hsub : L ∪ R ⊆ (Finset.Ioc N h).filter empty := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨hyI, hempty⟩ := Finset.mem_filter.mp hy
      have := Finset.mem_Ioo.mp hyI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨this.1, by omega⟩, hempty⟩
    · obtain ⟨hyI, hempty⟩ := Finset.mem_filter.mp hy
      have := Finset.mem_Icc.mp hyI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, this.2⟩, hempty⟩
  have hholes := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd] at hholes
  have hpairs := outer_pairs (N := N) (by omega) hA ha
  rw [show n / 2 = h by omega] at hpairs
  have hleft := hlow x hx hsmall
  have hright := hmiddle (N - x) (by omega) (by omega)
  unfold L R empty at hholes
  omega

end Erdos361.Reciprocal
