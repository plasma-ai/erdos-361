module

public import Erdos361.Exact.TenHighDefs
import all Erdos361.Exact.FifthsBandRank
import Erdos361.Exact.TenHighCharge
import all Erdos361.Exact.TenHighRight
import all Erdos361.Exact.TenHighTransfer
import Erdos361.Exact.TenRank
import Mathlib.Tactic.Linarith

/-!
# Upper endpoint constraints for three complete bands

Use the partitions 2 + 4 + 4 and 1 + 2 + 3 + 4. Sums from
bands one and three or two copies of band two charge the upper
side of band four. The third band needs no charges.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

variable {A S : Finset ℕ} {t D p : ℕ}

/-- One term of band two and two terms of band four must fall
short of the target after adding the low terms. -/
private theorem ten_side_partition (ha : Avoids A (110 * t)) (hD : 1200 ≤ D)
    (ht : 1000000 * D ≤ t) (hs : S ⊆ A ∩ Icc 1 D) (hp : p = ∑ x ∈ S, x) (hu : p ≤ 3 * D)
    (hsize : ∀ j ∈ Icc 1 4, j * t ≤ (tenHighHi A t D j).card + t / 2 + 20 * D) :
    tenHighB A t D 2 + 2 * tenHighB A t D 4 + p ≤ 0 := by
  have hY : tenHighHi A t D 2 ⊆ Ioc (20 * t + t / 2) (22 * t + D) := inter_subset_right
  have hW : tenHighHi A t D 4 ⊆ Ioc (40 * t + t / 2) (44 * t + D) := inter_subset_right
  have hy := hsize 2 (by decide)
  have hw := hsize 4 (by decide)
  unfold tenHighB
  by_contra! h
  obtain ⟨Q, hq, T, ht', R, hr, _, _, _, heq⟩ :=
    ten_rank_high (i := 1) (j := 2) (k := 0) (s := 110 * t - p) hY hW (empty_subset (Ioc 0 0))
      (by decide) (by decide) (by omega) (by omega) (by decide) (by omega) (by omega)
  rw [subset_empty.mp hr, sum_empty] at heq
  have hno := ten_high_no_right_sum ha hD ht hs (empty_subset _) hq (empty_subset _) ht'
  simp only [sum_empty] at hno
  omega

/-- Two distinct upper terms in band two lose one site relative
to twice the same rank. Every missing sum costs an empty pair. -/
private theorem ten_side_double (ha : Avoids A (110 * t)) (hD : 1200 ≤ D)
    (ht : 1000000 * D ≤ t) (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D)
    (hs : S ⊆ A ∩ Icc 1 D) (hp : p = ∑ x ∈ S, x) (hu : p ≤ 3 * D)
    (hsize : ∀ j ∈ Icc 1 4, j * t ≤ (tenHighHi A t D j).card + t / 2 + 20 * D) :
    2 * tenHighB A t D 2 + p ≤ tenHighB A t D 4 +
      ↑(tenHighEmpty A t (40 * t + t / 2 + 1) (44 * t + 10 * D)) + 1 := by
  let u := 40 * t + 2 * (t / 2) + 2 * (tenHighHi A t D 2).card + p - 1
  have htop : u ≤ 44 * t + 10 * D := by
    have := high_top_bound A t D 2
    unfold u
    omega
  have hrep (y : ℕ) (hy : y ∈ Icc (40 * t + t / 2 + 1) u) : tenHighSum A t y := by
    obtain ⟨hl, hr⟩ := mem_Icc.mp hy
    by_cases hm : y + D ≤ 44 * t
    · exact ten_high_dense hD ht hH (j := 4) (by decide) (by decide) (by omega) hm
    have h₂ := hsize 2 (by simp)
    unfold u at hr
    have hY : tenHighHi A t D 2 ⊆ Ioc (20 * t + t / 2) (22 * t + D) := inter_subset_right
    obtain ⟨P, hP, hsum⟩ := fifths_band_pair (s := y - p) hY (by omega) (by omega) (by omega)
    have hdis : Disjoint S P := by
      rw [disjoint_left]
      intro x hx hx'
      have := mem_Icc.mp (mem_inter.mp (hs hx)).2
      have := mem_Ioc.mp (hY (hP hx'))
      omega
    refine ⟨S ∪ P, union_subset (hs.trans inter_subset_left) (hP.trans inter_subset_left), ?_, ?_⟩
    · intro x hx
      rcases mem_union.mp hx with hx | hx
      · have := mem_Icc.mp (mem_inter.mp (hs hx)).2
        omega
      · have := mem_Ioc.mp (hY (hP hx))
        omega
    · rw [sum_union hdis, hsum, ← hp]
      omega
  have hsub : A ∩ Icc (40 * t + t / 2 + 1) u ⊆ tenHighHi A t D 4 := by
    intro y hy
    obtain ⟨hyA, hyI⟩ := mem_inter.mp hy
    have := mem_Icc.mp hyI
    have := ten_local_half ha hD hH hyA (by omega)
    exact mem_inter.mpr ⟨hyA, mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  have h := ten_high_charge ha (by omega) hrep hsub le_rfl htop
  unfold tenHighB
  unfold u at h
  omega

/-- Eliminate the fourth-band count from the two partitions and
the two estimates for its upper side. -/
theorem ten_side_right (ha : Avoids A (110 * t)) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D)
    (hs : S ⊆ A ∩ Icc 1 D) (hp : p = ∑ x ∈ S, x) (hu : p ≤ 3 * D)
    (he : 2 * (A ∩ Icc 1 D).card ≤ p + 1)
    (hsize : ∀ j ∈ Icc 1 4, j * t ≤ (tenHighHi A t D j).card + t / 2 + 20 * D) :
    tenHighB A t D 1 + tenHighB A t D 2 + tenHighB A t D 3 + (A ∩ Icc 1 D).card + 1 ≤
      (tenHighEmpty A t (40 * t + t / 2 + 1) (44 * t + 10 * D) : ℤ) := by
  have hpe : (A ∩ Icc 1 D).card ≤ p := by omega
  have h₂₄₄ := ten_side_partition ha hD ht hs hp hu hsize
  have h₁₂₃₄ := (ten_high_right ha hD ht hs hp hu hsize).2
  have h₁₃ := high_fourth_transfer ha hD ht hH hs hp hu hsize
  have h₂₂ := ten_side_double ha hD ht hH hs hp hu hsize
  have h : 5 * (tenHighB A t D 1 + tenHighB A t D 2 + tenHighB A t D 3) + 7 * p + 1 ≤
      4 * (tenHighEmpty A t (40 * t + t / 2 + 1) (44 * t + 10 * D) : ℤ) := by
    linarith only [h₂₄₄, h₁₂₃₄, h₁₃, h₂₂]
  omega

end Erdos361.Reciprocal
