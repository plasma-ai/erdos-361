module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Restricted sums from three bands

Take the first ranks of all three bands, leaving one free rank in
each of the first two. The two remaining terms can realize every
required sum up to the smaller available width.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem rank_prefix {A : Finset ℕ} {a U i : ℕ} (hA : A ⊆ Finset.Icc a U)
    (ha : 0 < a) (hi : i ≤ A.card) :
    ∃ X ⊆ A, X.card = i ∧ i * a ≤ ∑ x ∈ X, x ∧
      ∑ x ∈ X, x ≤ i * (U - A.card) + i * (i + 1) / 2 := by
  induction i generalizing A with
  | zero => exact ⟨∅, Finset.empty_subset _, by simp⟩
  | succ i ih =>
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    let x := A.min' hne
    have hx : x ∈ A := Finset.min'_mem _ _
    have hxa := (Finset.mem_Icc.mp (hA hx)).1
    have hsub : A ⊆ Finset.Icc x U := fun y hy =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hy, (Finset.mem_Icc.mp (hA hy)).2⟩
    have hbound := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hbound
    have hsize := Finset.card_erase_of_mem hx
    obtain ⟨X, hX, hcard, hlo, hhi⟩ :=
      ih ((Finset.erase_subset x A).trans hA) (by omega)
    have hxX : x ∉ X := fun h => Finset.notMem_erase _ _ (hX h)
    refine ⟨insert x X, Finset.insert_subset hx (hX.trans (Finset.erase_subset _ _)), ?_⟩
    rw [Finset.card_insert_of_notMem hxX, Finset.sum_insert hxX, hcard]
    have htri : (i + 1) * (i + 1 + 1) = i * (i + 1) + 2 * (i + 1) := by ring
    rw [htri, Nat.succ_mul, Nat.succ_mul]
    rw [show U - (A.erase x).card = U - A.card + 1 by omega, Nat.mul_add, Nat.mul_one] at hhi
    omega

/-- Once the first i-1 terms have been reserved, one more term
would cost at most the remaining rank budget in a final segment. -/
private theorem rank_reserve {A : Finset ℕ} {a U i : ℕ} (hA : A ⊆ Finset.Icc a U)
    (ha : 0 < a) (hi : 0 < i) (hiA : i ≤ A.card) :
    ∃ X ⊆ A, X.card + 1 = i ∧ i * a ≤ (∑ x ∈ X, x) + a ∧
      (∑ x ∈ X, x) + (U - (A \ X).card + 1) ≤ i * (U - A.card) + i * (i + 1) / 2 := by
  obtain _ | i := i
  · omega
  obtain ⟨X, hX, hcard, hlo, hhi⟩ := rank_prefix (i := i) hA ha (by omega)
  refine ⟨X, hX, ?_⟩
  have hbound := Finset.card_le_card hA
  rw [Nat.card_Icc] at hbound
  have htri : (i + 1) * (i + 1 + 1) = i * (i + 1) + 2 * (i + 1) := by ring
  rw [Finset.card_sdiff_of_subset hX, htri, Nat.succ_mul, Nat.succ_mul]
  omega

/-- If no pair gives s, then A shifted by V and B reflected about
(s+V)/2 occupy disjoint slots in the same interval. -/
private theorem rank_pair {A B : Finset ℕ} {a b U V s : ℕ}
    (hA : A ⊆ Finset.Icc a U) (hB : B ⊆ Finset.Icc b V)
    (ha : a ≤ U) (hl : U - A.card + 1 + (V - B.card + 1) ≤ s)
    (h₁ : s ≤ a + V) (h₂ : s ≤ b + U) :
    ∃ x ∈ A, ∃ y ∈ B, x + y = s := by
  by_contra! h
  let f (x : ℕ) := x + V
  let g (y : ℕ) := s + V - y
  have hinjf : (A : Set ℕ).InjOn f := by
    intro x _ y _ hxy
    exact Nat.add_right_cancel hxy
  have hinjg : (B : Set ℕ).InjOn g := by
    intro x hx y hy hxy
    have := Finset.mem_Icc.mp (hB hx)
    have := Finset.mem_Icc.mp (hB hy)
    unfold g at hxy
    omega
  have hd : Disjoint (A.image f) (B.image g) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hz'
    have := Finset.mem_Icc.mp (hB hy)
    apply h x hx y hy
    unfold f g at he
    omega
  have hsub : A.image f ∪ B.image g ⊆ Finset.Icc s (U + V) := by
    intro z hz
    rw [Finset.mem_Icc]
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      have := Finset.mem_Icc.mp (hA hx)
      unfold f
      omega
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      have := Finset.mem_Icc.mp (hB hy)
      unfold g
      omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn hinjf,
    Finset.card_image_of_injOn hinjg, Nat.card_Icc] at hcard
  omega

/-- A sum near the lower ends can be realized with the prescribed
multiplicities if it reaches the bound for three final segments. -/
theorem ten_rank {A B C : Finset ℕ} {a b c U V W i j k s : ℕ}
    (hA : A ⊆ Finset.Icc a U) (hB : B ⊆ Finset.Icc b V) (hC : C ⊆ Finset.Icc c W)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hi : 0 < i) (hj : 0 < j)
    (hiA : i ≤ A.card) (hjB : j ≤ B.card) (hkC : k ≤ C.card)
    (hl : i * (U - A.card) + i * (i + 1) / 2 + (j * (V - B.card) + j * (j + 1) / 2) +
      (k * (W - C.card) + k * (k + 1) / 2) ≤ s)
    (hu : s ≤ i * a + j * b + k * c + min (U - a) (V - b)) :
    ∃ X ⊆ A, ∃ Y ⊆ B, ∃ Z ⊆ C, X.card = i ∧ Y.card = j ∧ Z.card = k ∧
      (∑ x ∈ X, x) + (∑ y ∈ Y, y) + (∑ z ∈ Z, z) = s := by
  obtain ⟨X, hX, hXc, hXl, hXu⟩ := rank_reserve hA ha hi hiA
  obtain ⟨Y, hY, hYc, hYl, hYu⟩ := rank_reserve hB hb hj hjB
  obtain ⟨Z, hZ, hZc, hZl, hZu⟩ := rank_prefix hC hc hkC
  have hac := Finset.card_le_card hA
  have hbc := Finset.card_le_card hB
  rw [Nat.card_Icc] at hac hbc
  let t := s - ((∑ x ∈ X, x) + (∑ y ∈ Y, y) + (∑ z ∈ Z, z))
  have ht : U - (A \ X).card + 1 + (V - (B \ Y).card + 1) ≤ t := by
    unfold t
    omega
  have ht' : (∑ x ∈ X, x) + (∑ y ∈ Y, y) + (∑ z ∈ Z, z) + t = s := by
    unfold t
    omega
  obtain ⟨x, hx, y, hy, heq⟩ := rank_pair
    (Finset.sdiff_subset.trans hA) (Finset.sdiff_subset.trans hB)
    (by omega) ht (by omega) (by omega)
  obtain ⟨hxA, hxX⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hyB, hyY⟩ := Finset.mem_sdiff.mp hy
  refine ⟨insert x X, Finset.insert_subset hxA hX, insert y Y, Finset.insert_subset hyB hY,
    Z, hZ, ?_⟩
  rw [Finset.card_insert_of_notMem hxX, Finset.card_insert_of_notMem hyY,
    Finset.sum_insert hxX, Finset.sum_insert hyY]
  omega

/-- Reflect each band separately. The rank threshold for the reflected
set complements the maximum possible sum in an initial segment. -/
private theorem rank_reflect {A : Finset ℕ} {a U i : ℕ} (hA : A ⊆ Finset.Ioc a U)
    (hiA : i ≤ A.card) :
    ∃ X ⊆ Finset.Icc 1 (U - a), X.card = A.card ∧
      i * (U - a - X.card) + i * (i + 1) / 2 + i * (a + A.card) =
        i * (U + 1) + i * (i - 1) / 2 ∧
      ∀ Y ⊆ X, Y.card = i → ∃ Z ⊆ A, Z.card = i ∧
        (∑ y ∈ Y, y) + (∑ z ∈ Z, z) = i * (U + 1) := by
  let f (x : ℕ) := U + 1 - x
  have hinj : (A : Set ℕ).InjOn f := by
    intro x hx y hy he
    have := Finset.mem_Ioc.mp (hA hx)
    have := Finset.mem_Ioc.mp (hA hy)
    unfold f at he
    omega
  have hsub : A.image f ⊆ Finset.Icc 1 (U - a) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have := Finset.mem_Ioc.mp (hA hx)
    unfold f
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcard := Finset.card_image_of_injOn hinj
  refine ⟨A.image f, hsub, hcard, ?_, ?_⟩
  · rw [hcard]
    have hbound := Finset.card_le_card hA
    rw [Nat.card_Ioc] at hbound
    by_cases hi : i = 0
    · simp [hi]
    have he : i * (U - a - A.card) + i * (a + A.card) = i * U := by
      rw [← Nat.mul_add, show U - a - A.card + (a + A.card) = U by omega]
    have htri : i * (i + 1) = i * (i - 1) + 2 * i := by
      rw [show i + 1 = i - 1 + 2 by omega, Nat.mul_add, mul_comm i 2]
    rw [Nat.mul_succ i U]
    omega
  · intro Y hY hi
    obtain ⟨Z, hZ, rfl⟩ := Finset.subset_image_iff.mp hY
    have hinjZ : (Z : Set ℕ).InjOn f := hinj.mono hZ
    rw [Finset.card_image_of_injOn hinjZ] at hi
    refine ⟨Z, hZ, hi, ?_⟩
    rw [Finset.sum_image hinjZ, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _z ∈ Z, (U + 1) := Finset.sum_congr rfl fun z hz => by
        have := Finset.mem_Ioc.mp (hA (hZ hz))
        unfold f
        omega
      _ = i * (U + 1) := by rw [Finset.sum_const, smul_eq_mul, hi]

/-- The reflected rank argument gives every target close to the top
that does not exceed the sum bound for three initial segments. -/
theorem ten_rank_high {A B C : Finset ℕ} {a b c U V W i j k s : ℕ}
    (hA : A ⊆ Finset.Ioc a U) (hB : B ⊆ Finset.Ioc b V) (hC : C ⊆ Finset.Ioc c W)
    (hi : 0 < i) (hj : 0 < j) (hiA : i ≤ A.card) (hjB : j ≤ B.card) (hkC : k ≤ C.card)
    (hl : i * U + j * V + k * W < s + min (U - a) (V - b))
    (hu : s + i * (i - 1) / 2 + j * (j - 1) / 2 + k * (k - 1) / 2 ≤
      i * (a + A.card) + j * (b + B.card) + k * (c + C.card)) :
    ∃ X ⊆ A, ∃ Y ⊆ B, ∃ Z ⊆ C, X.card = i ∧ Y.card = j ∧ Z.card = k ∧
      (∑ x ∈ X, x) + (∑ y ∈ Y, y) + (∑ z ∈ Z, z) = s := by
  obtain ⟨P, hP, hp, hep, hp'⟩ := rank_reflect hA hiA
  obtain ⟨Q, hQ, hq, heq, hq'⟩ := rank_reflect hB hjB
  obtain ⟨R, hR, hr, her, hr'⟩ := rank_reflect hC hkC
  let t := i * (U + 1) + j * (V + 1) + k * (W + 1) - s
  have ht : t + s = i * (U + 1) + j * (V + 1) + k * (W + 1) := by
    unfold t
    omega
  have ht' : t ≤ i * 1 + j * 1 + k * 1 + min (U - a - 1) (V - b - 1) := by
    rw [Nat.mul_succ i U, Nat.mul_succ j V, Nat.mul_succ k W] at ht
    simp only [Nat.mul_one]
    omega
  obtain ⟨X, hX, Y, hY, Z, hZ, hXi, hYj, hZk, hsum⟩ :=
    ten_rank hP hQ hR (by decide) (by decide) (by decide) hi hj
      (by omega) (by omega) (by omega) (by omega) ht'
  obtain ⟨X', hX', hXi', hx⟩ := hp' X hX hXi
  obtain ⟨Y', hY', hYj', hy⟩ := hq' Y hY hYj
  obtain ⟨Z', hZ', hZk', hz⟩ := hr' Z hZ hZk
  exact ⟨X', hX', Y', hY', Z', hZ', hXi', hYj', hZk', by omega⟩

end Erdos361.Reciprocal
