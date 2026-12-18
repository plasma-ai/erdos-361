module

public import Erdos361.Exact.TenHighDefs
import Erdos361.Exact.TenHighCharge
import Erdos361.Exact.TenHighLeftBound
import Erdos361.Exact.TenHighLeftRank

/-!
# Transferring sums to the fourth and fifth lower pieces

Near the endpoint, pair sums begin at the threshold set by the
two counts. The first band supplies all sums further into the
receiving band. Every missing sum costs a complementary pair.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

variable {A : Finset ℕ} {t D : ℕ}

private theorem left_card (j : ℕ) :
    (tenHighLo A t D j).card ≤ t / 2 + D + 1 := by
  have hsub : tenHighLo A t D j ⊆ Icc (10 * j * t - D) (10 * j * t + t / 2) := inter_subset_right
  have h := card_le_card hsub
  rw [Nat.card_Icc] at h
  omega

/-- Charge each missing sum from the first represented site through
the splitting point. Even a site below the end margin is charged. -/
private theorem left_charge {p count r : ℕ} (ha : Avoids A (110 * t))
    (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D)
    (hp : p = 4 ∨ p = 5) (hc : count ≤ 2 * (t / 2 + D + 1))
    (hnear : ∀ y, 10 * p * t + 2 * (t / 2) + 2 + r ≤ y + count →
      y ≤ 10 * p * t + D → tenHighSum A t y) :
    count ≤ t / 2 + (tenHighLo A t D p).card +
      tenHighEmpty A t (10 * p * t - 10 * D) (10 * p * t + t / 2) + 1 + r := by
  let l := 10 * p * t + 2 * (t / 2) + 2 + r - count
  let u := 10 * p * t + t / 2
  have hl : 10 * p * t - 10 * D ≤ l := by unfold l; omega
  have hu : u < 55 * t := by unfold u; rcases hp with rfl | rfl <;> omega
  have hrep (y : ℕ) (hy : y ∈ Icc l u) : tenHighSum A t y := by
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hy
    rcases le_or_gt y (10 * p * t + D) with h | h
    · exact hnear y (by unfold l at h₁; omega) h
    · apply ten_high_dense hD ht hH (j := p) (by omega) (by omega) h.le
      unfold u at h₂
      rcases hp with rfl | rfl <;> omega
  have hsub : A ∩ Icc l u ⊆ tenHighLo A t D p := by
    intro y hy
    obtain ⟨hyA, hyI⟩ := mem_inter.mp hy
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hyI
    have hloc := ten_local_half ha hD hH hyA (by omega)
    refine mem_inter.mpr ⟨hyA, mem_Icc.mpr ⟨?_, h₂⟩⟩
    rcases hp with rfl | rfl <;> omega
  have h := ten_high_charge ha hu hrep hsub hl le_rfl
  unfold l u at h
  rcases hp with rfl | rfl <;> omega

private theorem left_distinct {i j p : ℕ} (ha : Avoids A (110 * t))
    (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D)
    (hsize : ∀ j ∈ Icc 1 5, t / 2 ≤ (tenHighLo A t D j).card + 20 * D)
    (hi : 1 ≤ i) (hij : i < j) (hp : p = 4 ∨ p = 5) (he : i + j = p) :
    tenHighA A t D i + tenHighA A t D j ≤ tenHighA A t D p +
      ↑(tenHighEmpty A t (10 * p * t - 10 * D) (10 * p * t + t / 2)) + 1 := by
  have h₁ := hsize i (mem_Icc.mpr (by omega))
  have h₂ := hsize j (mem_Icc.mpr (by omega))
  have h₃ := left_card (A := A) (t := t) (D := D) i
  have h₄ := left_card (A := A) (t := t) (D := D) j
  have h₅ : 10 * t ≤ 10 * i * t := Nat.mul_le_mul_right _ (by omega)
  have h₆ : 10 * i * t + 10 * t ≤ 10 * j * t := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₇ : 10 * j * t ≤ 50 * t := Nat.mul_le_mul_right _ (by omega)
  have h₈ : 10 * i * t + 10 * j * t = 10 * p * t := by rw [← Nat.add_mul, ← Nat.mul_add, he]
  have h := left_charge (p := p) (count := (tenHighLo A t D i).card + (tenHighLo A t D j).card)
    (r := 0) ha hD ht hH hp (by omega) (by
      intro y hl hu
      apply ten_high_left_pair
        (show tenHighLo A t D i ⊆ A ∩ Icc (10 * i * t - D) (10 * i * t + t / 2) from Subset.rfl)
        (show tenHighLo A t D j ⊆ A ∩ Icc (10 * j * t - D) (10 * j * t + t / 2) from Subset.rfl)
        <;> omega)
  unfold tenHighA
  omega

private theorem left_double (ha : Avoids A (110 * t))
    (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D)
    (hsize : ∀ j ∈ Icc 1 5, t / 2 ≤ (tenHighLo A t D j).card + 20 * D) :
    2 * tenHighA A t D 2 ≤ tenHighA A t D 4 +
      ↑(tenHighEmpty A t (40 * t - 10 * D) (40 * t + t / 2)) + 2 := by
  have h₂ := hsize 2 (by decide)
  have hc := left_card (A := A) (t := t) (D := D) 2
  have h := left_charge (p := 4) (count := 2 * (tenHighLo A t D 2).card)
    (r := 1) ha hD ht hH (by decide) (by omega) (by
      intro y hl hu
      apply ten_high_left_double
        (show tenHighLo A t D 2 ⊆ A ∩ Icc (20 * t - D) (20 * t + t / 2) from Subset.rfl)
        <;> omega)
  rw [show 10 * 4 = (40 : ℕ) from rfl] at h
  unfold tenHighA
  omega

/-- Two partitions of eleven and four transfers to later bands. -/
theorem ten_high_left (ha : Avoids A (110 * t)) (hD : 1200 ≤ D)
    (ht : 1000000 * D ≤ t) (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D)
    (hsize : ∀ j ∈ Icc 1 5, t / 2 ≤ (tenHighLo A t D j).card + 20 * D) :
    tenHighA A t D 2 + tenHighA A t D 4 + tenHighA A t D 5 ≤ 2 ∧
    tenHighA A t D 1 + 2 * tenHighA A t D 5 ≤ 3 ∧
    tenHighA A t D 1 + tenHighA A t D 3 ≤ tenHighA A t D 4 +
      ↑(tenHighEmpty A t (40 * t - 10 * D) (40 * t + t / 2)) + 1 ∧
    2 * tenHighA A t D 2 ≤ tenHighA A t D 4 +
      ↑(tenHighEmpty A t (40 * t - 10 * D) (40 * t + t / 2)) + 2 ∧
    tenHighA A t D 2 + tenHighA A t D 3 ≤ tenHighA A t D 5 +
      ↑(tenHighEmpty A t (50 * t - 10 * D) (50 * t + t / 2)) + 1 ∧
    tenHighA A t D 1 + tenHighA A t D 4 ≤ tenHighA A t D 5 +
      ↑(tenHighEmpty A t (50 * t - 10 * D) (50 * t + t / 2)) + 1 := by
  obtain ⟨h₁, h₂⟩ := ten_high_left_bound ha hD ht hsize
  exact ⟨h₁, h₂, left_distinct ha hD ht hH hsize (by decide) (by decide) (by decide) rfl,
    left_double ha hD ht hH hsize,
    left_distinct ha hD ht hH hsize (by decide) (by decide) (by decide) rfl,
    left_distinct ha hD ht hH hsize (by decide) (by decide) (by decide) rfl⟩

end Erdos361.Reciprocal
