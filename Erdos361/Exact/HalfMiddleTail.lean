module

public import Erdos361.Exact.HalfMiddleCount
public import Erdos361.Reciprocal.Lower
import Erdos361.Exact.SevenNear

/-!
# Transfer from a single prefix toward one half

A competitive set must fill almost every position in the added interval
when the prefix has the sharp leading bound. A position congruent to
the target rules out the alternative of dense multiples of seven.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Two possible shapes for each competitive set through the starting cutoff. -/
def HalfMiddleControl (T n : ℕ) : Prop :=
  ∀ C ⊆ Icc 1 T, Avoids C n → T - n / 3 + 1 ≤ C.card →
    HalfMiddleDense T n C ∨ 1000000 * ((multiplesInInterval T 7 \ C).card + 100) ≤ n

private theorem half_middle_residue {A : Finset ℕ} {T N n : ℕ}
    (htu : T ≤ N) (hu : 2 * N < n) (hs : 7 * ((Ioc T N \ A).card + 1) ≤ N - T) :
    ∃ y ∈ A, T < y ∧ y ≤ N ∧ 7 ∣ y + 6 * n := by
  by_contra! h
  let f (i : ℕ) := n - 7 * i
  let D := Ioc ((n - N - 1) / 7) ((n - T - 1) / 7)
  have hslot (i : ℕ) (hi : i ∈ D) : T < f i ∧ f i ≤ N ∧ 7 ∣ f i + 6 * n := by
    obtain ⟨hl, hr⟩ := mem_Ioc.mp hi
    unfold f
    omega
  have hm : Set.MapsTo f D (Ioc T N \ A : Finset ℕ) := by
    intro i hi
    obtain ⟨hl, hr, hd⟩ := hslot i hi
    exact mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨hl, hr⟩, fun ha => h _ ha hl hr hd⟩
  have hinj : Set.InjOn f D := by
    intro i hi j hj heq
    obtain ⟨_, hi'⟩ := mem_Ioc.mp hi
    obtain ⟨_, hj'⟩ := mem_Ioc.mp hj
    unfold f at heq
    omega
  have hbound := card_le_card_of_injOn f hm hinj
  unfold D at hbound
  rw [Nat.card_Ioc] at hbound
  omega

/-- The tail contains a member of the target class. Together with the
multiples in the prefix it would give a forbidden distinct sum. -/
theorem half_middle_exclude {A : Finset ℕ} {T N n : ℕ}
    (hl : 20 * n ≤ 100 * T) (htu : T ≤ N) (hu : 2 * N < n) (ha : Avoids A n)
    (hs : 7 * ((Ioc T N \ A).card + 1) ≤ N - T)
    (hd : 1000000 * ((multiplesInInterval T 7 \ (A ∩ Icc 1 T)).card + 100) ≤ n) :
    False := by
  obtain ⟨y, hy, hyt, hyn, hy7⟩ := half_middle_residue htu hu hs
  have hcut := card_le_card (sdiff_subset_sdiff (Subset.refl (multiplesInInterval T 7))
    (inter_subset_left (s₁ := A) (s₂ := Icc 1 T)))
  have hB : {y} ⊆ A \ multiplesInInterval T 7 := by
    refine singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hy, fun hm => ?_⟩)
    exact hyt.not_ge (mem_Icc.mp (multiplesInInterval_subset T (by decide : 0 < 7) hm)).2
  exact seven_forbid hl ha (by omega) hB
    (by rw [sum_singleton]; omega) (by rwa [sum_singleton])

theorem half_middle_holes (A : Finset ℕ) (u T N : ℕ) :
    (Ioc u N \ A).card ≤ (Ioc u T \ (A ∩ Icc 1 T)).card + (Ioc T N \ A).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  obtain ⟨hi, hx⟩ := mem_sdiff.mp hx
  obtain ⟨hl, hr⟩ := mem_Ioc.mp hi
  rcases le_or_gt x T with h | h
  · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨hl, h⟩,
      fun hc => hx (mem_inter.mp hc).1⟩)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨h, hr⟩, hx⟩)

theorem half_middle_transfer {A : Finset ℕ} {T N n : ℕ}
    (hl : 4 * n < 9 * T) (htu : T ≤ N) (hu : 2 * N < n)
    (hbound : 7 * intervalMaximumSize T n + 7 * (n / 3) ≤ N + 6 * T)
    (hc : HalfMiddleControl T n) (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hsize : N - n / 3 + 1 ≤ A.card) : HalfMiddleDense N n A := by
  let C := A ∩ Icc 1 T
  have hav : Avoids C n := fun B hB =>
    ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans inter_subset_left))
  have hmax : C.card ≤ intervalMaximumSize T n :=
    le_intervalMaximumSize inter_subset_right hav
  have hsplit : A.card ≤ C.card + (Ioc T N ∩ A).card := by
    refine (card_le_card ?_).trans (card_union_le C (Ioc T N ∩ A))
    intro x hx
    obtain ⟨h1, hn⟩ := mem_Icc.mp (hA hx)
    rcases le_or_gt x T with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨hx, mem_Icc.mpr ⟨h1, h⟩⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_Ioc.mpr ⟨h, hn⟩, hx⟩)
  have htail := card_sdiff_add_card_inter (Ioc T N) A
  rw [Nat.card_Ioc] at htail
  have hs : 7 * ((Ioc T N \ A).card + 1) ≤ N - T := by omega
  rcases hc C inter_subset_right hav (by omega) with hd | hd
  · have hholes := half_middle_holes A (n / 3) T N
    change (Ioc (n / 3) N \ A).card ≤ (Ioc (n / 3) T \ C).card + (Ioc T N \ A).card at hholes
    unfold HalfMiddleDense at hd ⊢
    omega
  · exact (half_middle_exclude (by omega) htu hu ha hs hd).elim

end Erdos361.Reciprocal
