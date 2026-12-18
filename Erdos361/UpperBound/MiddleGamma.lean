module

public import Erdos361.Reciprocal.LevGrowth
public import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Tactic.Ring

/-! # A sharp conductor bound from Lev's one-step growth inequality -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- When a set contained in a submonoid misses at most t/2 points of a prefix
through K ≥ t, complementary pairs through t force t into the submonoid. -/
private theorem mem_of_few_prefix_holes {S : AddSubmonoid ℕ} {A : Finset ℕ} {t K : ℕ}
    (hAS : ∀ x ∈ A, x ∈ S) (hA : A ⊆ Finset.Icc 0 K) (ht : t ≤ K)
    (hdense : 2 * (K + 1) ≤ 2 * A.card + t) : t ∈ S := by
  classical
  by_contra hmiss
  let I := Finset.Icc 0 t
  let C := I.filter (· ∈ S)
  have hCI : C ⊆ I := Finset.filter_subset ..
  have hpair : C.card ≤ (I \ C).card := by
    apply Finset.card_le_card_of_injOn (t - ·)
    · intro x hx
      have hxle := (Finset.mem_Icc.mp (hCI hx)).2
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le ..⟩, ?_⟩
      intro hy
      have hsum := S.add_mem (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      exact hmiss ((Nat.add_sub_of_le hxle) ▸ hsum)
    · intro x hx y hy hxy
      have hxle := (Finset.mem_Icc.mp (hCI hx)).2
      have hyle := (Finset.mem_Icc.mp (hCI hy)).2
      change t - x = t - y at hxy
      omega
  have hholes : I \ C ⊆ Finset.Icc 0 K \ A := by
    intro x hx
    obtain ⟨hI, hC⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨Finset.Icc_subset_Icc le_rfl ht hI,
      fun hxA => hC (Finset.mem_filter.mpr ⟨hI, hAS _ hxA⟩)⟩
  have hcut : (I \ C).card + C.card = t + 1 := by
    simpa [I] using Finset.card_sdiff_add_card_eq_card hCI
  have hfull : (Finset.Icc 0 K \ A).card + A.card = K + 1 := by
    simpa using Finset.card_sdiff_add_card_eq_card hA
  have hle := Finset.card_le_card hholes
  omega

/-- The exact triangular increment before the Lev growth bound saturates. -/
private theorem triangular_growth {c : ℕ → ℕ} {κ m L : ℕ} (hzero : c 0 = 1)
    (hsmall : κ * m < L)
    (hgrowth : ∀ j, c j + min L ((j + 1) * m + 1) ≤ c (j + 1)) :
    ∀ j ≤ κ, 2 + j * ((j + 1) * m + 2) ≤ 2 * c j := by
  intro j hj
  induction j with
  | zero => simp [hzero]
  | succ j ih =>
    have hbound := Nat.mul_le_mul_right m hj
    have hstep := hgrowth j
    rw [min_eq_right (by omega)] at hstep
    have hprev := ih (by omega)
    have hsplit : (j + 1) * ((j + 1 + 1) * m + 2) =
        j * ((j + 1) * m + 2) + 2 * ((j + 1) * m + 1) := by ring
    rw [hsplit]
    omega

/-- Let κ be the last unsaturated index in Lev's growth bound. A normalized set
generates every integer t with 2κL ≤ t + κ((κ+1)(|B|-2)+2). -/
theorem mem_submonoid_of_lev_growth {S : AddSubmonoid ℕ} {B : Finset ℕ} {L κ t : ℕ}
    (hzero : 0 ∈ B) (htop : L ∈ B) (hbounded : B ⊆ Finset.Icc 0 L)
    (hgcd : B.gcd id = 1) (hcard : 3 ≤ B.card) (hBS : ∀ x ∈ B, x ∈ S)
    (hsmall : κ * (B.card - 2) < L) (hlarge : L ≤ (κ + 1) * (B.card - 2))
    (hmargin : 2 * (κ * L) ≤ t + κ * ((κ + 1) * (B.card - 2) + 2)) : t ∈ S := by
  let m := B.card - 2
  let c := fun j => (repeatedSumset B j).card
  have hstep : ∀ j, c j + min L ((j + 1) * m + 1) ≤ c (j + 1) :=
    lev_growth hzero htop hbounded hgcd hcard
  change κ * m < L at hsmall
  change L ≤ (κ + 1) * m at hlarge
  have hbase := triangular_growth (show c 0 = 1 by simp [c]) hsmall hstep κ le_rfl
  have htail (j : ℕ) (hj : κ ≤ j) :
      2 * (j * L + 1) + κ * ((κ + 1) * m + 2) ≤ 2 * c j + 2 * (κ * L) := by
    induction j, hj using Nat.le_induction with
    | base => omega
    | succ j hj ih =>
      have hsat : (κ + 1) * m ≤ (j + 1) * m := Nat.mul_le_mul_right m (by omega)
      have hnext := hstep j
      rw [min_eq_left (by omega)] at hnext
      rw [Nat.add_mul j 1 L, Nat.one_mul]
      omega
  let j := κ + t
  have hL : 0 < L := Nat.zero_lt_of_lt hsmall
  have ht : t ≤ j * L := (Nat.le_add_left t κ).trans (Nat.le_mul_of_pos_right _ hL)
  refine mem_of_few_prefix_holes (A := repeatedSumset B j) ?_ (repeatedSumset_subset_Icc hbounded j) ht ?_
  · intro x hx
    obtain ⟨xs, _, hmem, hsum⟩ := mem_repeatedSumset.mp hx
    exact hsum ▸ S.list_sum_mem (fun y hy => hBS _ (hmem y hy))
  · change 2 * (j * L + 1) ≤ 2 * c j + t
    have hcount := htail j (Nat.le_add_right ..)
    change 2 * (κ * L) ≤ t + κ * ((κ + 1) * m + 2) at hmargin
    omega

end Erdos361.Reciprocal
