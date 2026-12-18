module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finset.Card

/-! # Three-letter sums of order-nine supports -/

@[expose] public section

open scoped Pointwise

namespace Erdos361

/-- A three-label support consisting of zero and two distinct nonzero labels hits both
nonzero multiples of three. -/
private theorem orderNineTriplePair : ∀ x y : ZMod 9, x ≠ 0 → y ≠ 0 → x ≠ y →
    (3 : ZMod 9) ∈ ({0, x, y} : Finset (ZMod 9)) + {0, x, y} + {0, x, y} ∧
      (6 : ZMod 9) ∈ ({0, x, y} : Finset (ZMod 9)) + {0, x, y} + {0, x, y} := by
  decide +kernel

/-- A three-label support containing zero in `ZMod 9` has both `3` and `6` in its threefold sum. -/
theorem orderNineTripleMem (I : Finset (ZMod 9)) (hzero : 0 ∈ I) (hcard : I.card = 3) :
    (3 : ZMod 9) ∈ I + I + I ∧ (6 : ZMod 9) ∈ I + I + I := by
  have herase : (I.erase 0).card = 2 := by
    have h := Finset.card_erase_add_one hzero
    omega
  obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp herase
  have hx : x ∈ I.erase 0 := by simp [hpair]
  have hy : y ∈ I.erase 0 := by simp [hpair]
  rw [← Finset.insert_erase hzero, hpair]
  exact orderNineTriplePair x y (Finset.mem_erase.mp hx).1 (Finset.mem_erase.mp hy).1 hxy

/-- **Nested form.** The first copy of a three-label support can be enlarged while preserving
either target hit. -/
theorem orderNineTripleMem_of_subset {I J : Finset (ZMod 9)} (hzero : 0 ∈ I)
    (hcard : I.card = 3) (hsub : I ⊆ J) {b : ZMod 9} (hb : b = 3 ∨ b = 6) :
    b ∈ J + I + I := by
  have hhit := orderNineTripleMem I hzero hcard
  have hsum : I + I + I ⊆ J + I + I :=
    Finset.add_subset_add (Finset.add_subset_add hsub (Finset.Subset.refl I)) (Finset.Subset.refl I)
  rcases hb with rfl | rfl
  · exact hsum hhit.1
  · exact hsum hhit.2

/-- Nested supports with total rank five and zero in the smaller support hit either nonzero
multiple of three with three copies of the larger support. -/
theorem orderNineTripleMem_of_card_add {U V : Finset (ZMod 9)} (hzero : 0 ∈ U)
    (hsub : U ⊆ V) (hcards : U.card + V.card = 5) {b : ZMod 9} (hb : b = 3 ∨ b = 6) :
    b ∈ V + V + V := by
  have h₀ : 0 ∈ V := hsub hzero
  have hcard := Finset.card_le_card hsub
  have herase : 2 ≤ (V.erase 0).card := by
    have h := Finset.card_erase_add_one h₀
    omega
  obtain ⟨I, hI, hIcard⟩ := Finset.exists_subset_card_eq herase
  have hI₀ : (0 : ZMod 9) ∉ I := fun h => Finset.notMem_erase 0 V (hI h)
  have hIV : insert 0 I ⊆ V := Finset.insert_subset_iff.mpr ⟨h₀, hI.trans (Finset.erase_subset 0 V)⟩
  have hIcard' : (insert 0 I).card = 3 := by rw [Finset.card_insert_of_notMem hI₀, hIcard]
  have hhit := orderNineTripleMem (insert 0 I) (Finset.mem_insert_self ..) hIcard'
  have hsum : insert 0 I + insert 0 I + insert 0 I ⊆ V + V + V :=
    Finset.add_subset_add (Finset.add_subset_add hIV hIV) hIV
  rcases hb with rfl | rfl
  · exact hsum hhit.1
  · exact hsum hhit.2

end Erdos361
