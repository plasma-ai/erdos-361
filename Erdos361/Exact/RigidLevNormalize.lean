module

public import Erdos361.Reciprocal.Normalization
public import Erdos361.Reciprocal.RepeatedSumset
public import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Tactic.Ring

/-!
# Normalization and the complementary-pair bound for reciprocal rigidity
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Recover the exact gcd and endpoint of the normalization, and the entire
normalized set when the original gcd is one. -/
theorem rigid_lev_normalize {A : Finset ℕ} {N : ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hcard : 2 ≤ A.card) :
    ∃ (d L : ℕ) (B : Finset ℕ), d = A.gcd id ∧ 0 < d ∧ A.card ≤ L ∧
      d * L = A.sup id ∧ d * L ≤ N ∧ 0 ∈ B ∧ L ∈ B ∧ B ⊆ Finset.Icc 0 L ∧
      B.gcd id = 1 ∧ B.card = A.card + 1 ∧ (∀ x ∈ B, x ≠ 0 → d * x ∈ A) ∧
      (d = 1 → B = insert 0 A) := by
  obtain ⟨d, L, B, hd, _, _, hN, hzero, htop, hB, hgcd, hsize, hmem⟩ :=
    exists_gcd_normalization hsub hcard
  have hL : A.card ≤ L := by
    have := Finset.card_le_card hB
    rw [Nat.card_Icc] at this
    omega
  have hA0 : 0 ∉ A := fun h => by simpa using (Finset.mem_Icc.mp (hsub h)).1
  have himage : B.image (d * ·) = insert 0 A := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      by_cases hy0 : y = 0
      · simp [hy0]
      exact Finset.mem_insert_of_mem (hmem y hy hy0)
    · rw [Finset.card_image_of_injOn (fun _ _ _ _ h => Nat.mul_left_cancel hd h),
        Finset.card_insert_of_notMem hA0, hsize]
  refine ⟨d, L, B, ?_, hd, hL, ?_, hN, hzero, htop, hB, hgcd, hsize, hmem, ?_⟩
  · have hg := congrArg (fun X : Finset ℕ => X.gcd id) himage
    rw [← Finset.gcd_eq_gcd_image] at hg
    change (B.gcd fun x => d * id x) = _ at hg
    rw [Finset.gcd_mul_left] at hg
    simpa [hgcd] using hg
  · refine le_antisymm (Finset.le_sup (f := id) (hmem L htop (by omega))) ?_
    apply Finset.sup_le
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (himage.symm ▸
      (Finset.mem_insert_of_mem hx : x ∈ insert 0 A) : x ∈ B.image (d * ·))
    exact Nat.mul_le_mul_left d (Finset.mem_Icc.mp (hB hy)).2
  · intro hd1
    simpa [hd1] using himage

/-- For a set in [0,W] missing all complementary pairs to y, the part
through y has at most half the available sites, even when y is even. -/
private theorem omitted_pair_count {T : Finset ℕ} {y W : ℕ} (hy : y ≤ W)
    (hT : T ⊆ Finset.Icc 0 W) (hmiss : ∀ x ∈ T, ∀ z ∈ T, x + z ≠ y) :
    2 * T.card + y ≤ 2 * W + 1 := by
  let C := T.filter (· ≤ y)
  have hsmall : C ⊆ Finset.Icc 0 y := fun _ hx =>
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_filter.mp hx).2⟩
  have hinj : C.card ≤ (Finset.Icc 0 y \ C).card := by
    apply Finset.card_le_card_of_injOn (y - ·)
    · intro x hx
      obtain ⟨hxT, hxy⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le _ _⟩, ?_⟩
      exact fun hz => hmiss x hxT (y - x) (Finset.mem_filter.mp hz).1 (Nat.add_sub_of_le hxy)
    · intro x hx z hz heq
      have hx' := (Finset.mem_Icc.mp (hsmall hx)).2
      have hz' := (Finset.mem_Icc.mp (hsmall hz)).2
      change y - x = y - z at heq
      omega
  have hlow := Finset.card_sdiff_add_card_eq_card hsmall
  rw [Nat.card_Icc] at hlow
  have hhigh : T \ C ⊆ Finset.Ioc y W := by
    intro z hz
    obtain ⟨hzT, hzC⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_Ioc.mpr ⟨Nat.lt_of_not_ge fun h => hzC (Finset.mem_filter.mpr ⟨hzT, h⟩),
      (Finset.mem_Icc.mp (hT hzT)).2⟩
  have hsize := Finset.card_le_card hhigh
  rw [Nat.card_Ioc] at hsize
  have hdecomp := Finset.card_sdiff_add_card_eq_card (show C ⊆ T from Finset.filter_subset _ _)
  omega

/-- If a submonoid omits n, no two sums of J normalized terms can
add to n / d. Scale the resulting cardinality bound back by d. -/
theorem rigid_lev_omission {S : AddSubmonoid ℕ} {B : Finset ℕ} {d L J n : ℕ}
    (hn : n ∉ S) (hd : d ∣ n) (hd0 : 0 < d) (hmem : ∀ x ∈ B, d * x ∈ S)
    (hB : B ⊆ Finset.Icc 0 L) (hJ : n ≤ J * (d * L)) :
    2 * (repeatedSumset B J).card * d + n ≤ 2 * J * (d * L) + d := by
  have hsum (x : ℕ) (hx : x ∈ repeatedSumset B J) : d * x ∈ S := by
    obtain ⟨xs, hlen, hxs, rfl⟩ := mem_repeatedSumset.mp hx
    clear hx hlen
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.sum_cons, Nat.mul_add]
      exact S.add_mem (hmem a (hxs a (by simp))) (ih fun b hb => hxs b (by simp [hb]))
  have hy : n / d ≤ J * L := (Nat.div_le_iff_le_mul_of_dvd hd0.ne' hd).mpr
    (by rwa [Nat.mul_assoc, Nat.mul_comm L d])
  have hcount := omitted_pair_count hy (repeatedSumset_subset_Icc hB J) (by
    intro x hx z hz heq
    have h := S.add_mem (hsum x hx) (hsum z hz)
    rw [← Nat.mul_add, heq, Nat.mul_div_cancel' hd] at h
    exact hn h)
  have hscaled := Nat.mul_le_mul_right d hcount
  rw [Nat.add_mul, Nat.div_mul_cancel hd, Nat.add_mul, Nat.one_mul] at hscaled
  rwa [show 2 * J * (d * L) = 2 * (J * L) * d by ring]

end Erdos361.Reciprocal
