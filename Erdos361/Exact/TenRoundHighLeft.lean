module

public import Erdos361.Exact.TenRoundHighDefs
import Erdos361.Exact.TenRoundHighCharge
import Erdos361.Exact.TenRoundHighLeftRank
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

variable {A : Finset ℕ} {U V t r D : ℕ}

private theorem left_card (j : ℕ) :
    (tenRoundHighLo A U t D j).card ≤ t / 2 + D + 1 := by
  have hsub : tenRoundHighLo A U t D j ⊆ Icc (j * U - D) (j * U + t / 2) := inter_subset_right
  have h := card_le_card hsub
  rw [Nat.card_Icc] at h
  omega

/-- The residue enters only through the target for labels 1, 2, 3 and 5. -/
private theorem left_bound (hn : 10 * V = 11 * U + r) (hr : r ≤ 10)
    (hw : U + t = V) (ha : Avoids A (10 * V)) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hsize : ∀ j ∈ Icc 1 5, t / 2 ≤ (tenRoundHighLo A U t D j).card + 20 * D) :
    tenRoundHighA A U t D 1 + tenRoundHighA A U t D 2 + tenRoundHighA A U t D 3 +
      tenRoundHighA A U t D 5 + (r : ℤ) ≤ 3 := by
  have hsub (j : ℕ) : tenRoundHighLo A U t D j ⊆ A ∩ Icc (j * U - D) (j * U + t / 2) :=
    Subset.rfl
  have h₁ := hsize 1 (by decide)
  have h₂ := hsize 2 (by decide)
  have h₃ := hsize 3 (by decide)
  have h₅ := hsize 5 (by decide)
  have := ten_round_high_left_rank ha (hsub 1) (hsub 2) (hsub 3) (hsub 5)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold tenRoundHighA
  omega

/-- Charge each missing sum from the first represented site through
the splitting point. Even a site below the end margin is charged. -/
private theorem left_charge {p count d : ℕ} (hn : 10 * V = 11 * U + r) (hr : r ≤ 10)
    (hw : U + t = V) (ha : Avoids A (10 * V))
    (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc U V \ A).card ≤ D)
    (hp : p = 4 ∨ p = 5) (hc : count ≤ 2 * (t / 2 + D + 1))
    (hnear : ∀ y, p * U + 2 * (t / 2) + 2 + d ≤ y + count →
      y ≤ p * U + D → tenRoundHighSum A V y) :
    count ≤ t / 2 + (tenRoundHighLo A U t D p).card +
      tenRoundHighEmpty A V (p * U - 10 * D) (p * U + t / 2) + 1 + d := by
  let l := p * U + 2 * (t / 2) + 2 + d - count
  let u := p * U + t / 2
  have hl : p * U - 10 * D ≤ l := by unfold l; omega
  have hu : u < 5 * V := by unfold u; rcases hp with rfl | rfl <;> omega
  have hrep (y : ℕ) (hy : y ∈ Icc l u) : tenRoundHighSum A V y := by
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hy
    rcases le_or_gt y (p * U + D) with h | h
    · exact hnear y (by unfold l at h₁; omega) h
    · apply ten_round_high_dense hw hD ht hH (j := p) (by omega) (by omega) h.le
      unfold u at h₂
      rcases hp with rfl | rfl <;> omega
  have hsub : A ∩ Icc l u ⊆ tenRoundHighLo A U t D p := by
    intro y hy
    obtain ⟨hyA, hyI⟩ := mem_inter.mp hy
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hyI
    have hloc := ten_round_local_half hn ha hD hH hyA (by omega)
    refine mem_inter.mpr ⟨hyA, mem_Icc.mpr ⟨?_, h₂⟩⟩
    rcases hp with rfl | rfl <;> omega
  have h := ten_round_high_charge ha hu hrep hsub hl le_rfl
  unfold l u at h
  rcases hp with rfl | rfl <;> omega

private theorem left_distinct {i j p : ℕ} (hn : 10 * V = 11 * U + r) (hr : r ≤ 10)
    (hw : U + t = V) (ha : Avoids A (10 * V))
    (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc U V \ A).card ≤ D)
    (hsize : ∀ j ∈ Icc 1 5, t / 2 ≤ (tenRoundHighLo A U t D j).card + 20 * D)
    (hi : 1 ≤ i) (hij : i < j) (hp : p = 4 ∨ p = 5) (he : i + j = p) :
    tenRoundHighA A U t D i + tenRoundHighA A U t D j ≤ tenRoundHighA A U t D p +
      ↑(tenRoundHighEmpty A V (p * U - 10 * D) (p * U + t / 2)) + 1 := by
  have h₁ := hsize i (mem_Icc.mpr (by omega))
  have h₂ := hsize j (mem_Icc.mpr (by omega))
  have h₃ := left_card (A := A) (U := U) (t := t) (D := D) i
  have h₄ := left_card (A := A) (U := U) (t := t) (D := D) j
  have h₅ : U ≤ i * U := Nat.le_mul_of_pos_left _ hi
  have h₆ : i * U + U ≤ j * U := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hij
  have h₇ : j * U ≤ 5 * U := Nat.mul_le_mul_right _ (by omega)
  have h₈ : i * U + j * U = p * U := by rw [← Nat.add_mul, he]
  have h := left_charge (p := p)
    (count := (tenRoundHighLo A U t D i).card + (tenRoundHighLo A U t D j).card) (d := 0)
    hn hr hw ha hD ht hH hp (by omega) (by
      intro y hl hu
      apply ten_high_left_pair
        (show tenRoundHighLo A U t D i ⊆ A ∩ Icc (i * U - D) (i * U + t / 2) from Subset.rfl)
        (show tenRoundHighLo A U t D j ⊆ A ∩ Icc (j * U - D) (j * U + t / 2) from Subset.rfl)
        <;> omega)
  unfold tenRoundHighA
  omega

private theorem left_double (hn : 10 * V = 11 * U + r) (hr : r ≤ 10)
    (hw : U + t = V) (ha : Avoids A (10 * V))
    (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc U V \ A).card ≤ D)
    (hsize : ∀ j ∈ Icc 1 5, t / 2 ≤ (tenRoundHighLo A U t D j).card + 20 * D) :
    2 * tenRoundHighA A U t D 2 ≤ tenRoundHighA A U t D 4 +
      ↑(tenRoundHighEmpty A V (4 * U - 10 * D) (4 * U + t / 2)) + 2 := by
  have h₂ := hsize 2 (by decide)
  have hc := left_card (A := A) (U := U) (t := t) (D := D) 2
  have h := left_charge (p := 4) (count := 2 * (tenRoundHighLo A U t D 2).card)
    (d := 1) hn hr hw ha hD ht hH (by decide) (by omega) (by
      intro y hl hu
      apply ten_high_left_double
        (show tenRoundHighLo A U t D 2 ⊆ A ∩ Icc (2 * U - D) (2 * U + t / 2) from Subset.rfl)
        <;> omega)
  unfold tenRoundHighA
  omega

/-- One partition of eleven and four transfers to later bands. -/
theorem ten_round_high_left (hn : 10 * V = 11 * U + r) (hr : r ≤ 10)
    (hw : U + t = V) (ha : Avoids A (10 * V)) (hD : 1200 ≤ D)
    (ht : 1000000 * D ≤ t) (hH : 1000 * (Ioc U V \ A).card ≤ D)
    (hsize : ∀ j ∈ Icc 1 5, t / 2 ≤ (tenRoundHighLo A U t D j).card + 20 * D) :
    tenRoundHighA A U t D 1 + tenRoundHighA A U t D 2 + tenRoundHighA A U t D 3 +
      tenRoundHighA A U t D 5 + (r : ℤ) ≤ 3 ∧
    tenRoundHighA A U t D 1 + tenRoundHighA A U t D 3 ≤ tenRoundHighA A U t D 4 +
      ↑(tenRoundHighEmpty A V (4 * U - 10 * D) (4 * U + t / 2)) + 1 ∧
    2 * tenRoundHighA A U t D 2 ≤ tenRoundHighA A U t D 4 +
      ↑(tenRoundHighEmpty A V (4 * U - 10 * D) (4 * U + t / 2)) + 2 ∧
    tenRoundHighA A U t D 2 + tenRoundHighA A U t D 3 ≤ tenRoundHighA A U t D 5 +
      ↑(tenRoundHighEmpty A V (5 * U - 10 * D) (5 * U + t / 2)) + 1 ∧
    tenRoundHighA A U t D 1 + tenRoundHighA A U t D 4 ≤ tenRoundHighA A U t D 5 +
      ↑(tenRoundHighEmpty A V (5 * U - 10 * D) (5 * U + t / 2)) + 1 := by
  have h := left_bound hn hr hw ha hD ht hsize
  exact ⟨h, left_distinct hn hr hw ha hD ht hH hsize (by decide) (by decide) (by decide) rfl,
    left_double hn hr hw ha hD ht hH hsize,
    left_distinct hn hr hw ha hD ht hH hsize (by decide) (by decide) (by decide) rfl,
    left_distinct hn hr hw ha hD ht hH hsize (by decide) (by decide) (by decide) rfl⟩

end Erdos361.Reciprocal
