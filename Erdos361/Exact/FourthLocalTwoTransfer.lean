module

public import Erdos361.Exact.FourthLocalTwoCharge
import Erdos361.Exact.TenHighLeftRank
import all Erdos361.Exact.TenRoundHighLeft
import all Erdos361.Exact.TenRoundHighTransfer

/-!
# Charging sums in bands three and four at one tenth

Use two ranks near the endpoints and the dense first band in the
interior. The receiving margins contain the entire transferred
interval, including the shift by the low prefix on the upper side.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

variable {A S : Finset ℕ} {U V t r D p : ℕ}

private theorem fourth_two_left_charge {k W count d : ℕ}
    (hn : 10 * U = 9 * V + 3 * r) (hw : U + t = V) (ha : Avoids A (10 * U))
    (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t) (hH : 1000 * (Ioc U V \ A).card ≤ D)
    (hk : k = 3 ∨ k = 4) (hW : W ≤ 20 * D) (hc : count ≤ 2 * (t / 2 + 1) + W)
    (hnear : ∀ y, k * U + 2 * (t / 2) + 2 + d ≤ y + count →
      y ≤ k * U + D → tenRoundHighSum A U y) :
    count ≤ t / 2 + (tenRoundHighLo A U t W k).card +
      tenRoundHighEmpty A U (k * U - W) (k * U + t / 2) + 1 + d := by
  let l := k * U + 2 * (t / 2) + 2 + d - count
  let u := k * U + t / 2
  have hl : k * U - W ≤ l := by unfold l; omega
  have hu : u < 5 * U := by unfold u; rcases hk with rfl | rfl <;> omega
  have hrep (y : ℕ) (hy : y ∈ Icc l u) : tenRoundHighSum A U y := by
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hy
    rcases le_or_gt y (k * U + D) with h | h
    · exact hnear y (by unfold l at h₁; omega) h
    apply fourth_local_two_dense hn hD hH (j := k) (by omega) (by omega) h.le
    unfold u at h₂
    rcases hk with rfl | rfl <;> omega
  have hsub : A ∩ Icc l u ⊆ tenRoundHighLo A U t W k := by
    intro y hy
    obtain ⟨hyA, hyI⟩ := mem_inter.mp hy
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hyI
    exact mem_inter.mpr ⟨hyA, mem_Icc.mpr ⟨hl.trans h₁, h₂⟩⟩
  have h := ten_round_high_charge ha hu hrep hsub hl le_rfl
  unfold l u at h
  rcases hk with rfl | rfl <;> omega

set_option maxHeartbeats 600000 in
/-- The lower transfers use labels 1 + 2, 1 + 3, and 2 + 2.
The repeated label costs one more rank. -/
theorem fourth_local_two_left_transfer (hn : 10 * U = 9 * V + 3 * r) (_hr : r ≤ 2)
    (hw : U + t = V) (ha : Avoids A (10 * U)) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc U V \ A).card ≤ D)
    (hlo : ∀ j ∈ Icc 1 2, t / 2 ≤ (tenRoundHighLo A U t D j).card + 20 * D)
    (hlo3 : t / 2 ≤ (tenRoundHighLo A U t (10 * D) 3).card + 20 * D) :
    tenRoundHighA A U t D 1 + tenRoundHighA A U t D 2 ≤
      tenRoundHighA A U t (10 * D) 3 + fourthTwoH A U t D 3 + 1 ∧
    tenRoundHighA A U t D 1 + tenRoundHighA A U t (10 * D) 3 ≤
      tenRoundHighA A U t (20 * D) 4 + fourthTwoH A U t D 4 + 1 ∧
    2 * tenRoundHighA A U t D 2 ≤
      tenRoundHighA A U t (20 * D) 4 + fourthTwoH A U t D 4 + 2 := by
  have hsub (W j : ℕ) : tenRoundHighLo A U t W j ⊆ A ∩ Icc (j * U - W) (j * U + t / 2) :=
    Subset.rfl
  have h₁ := hlo 1 (by decide)
  have h₂ := hlo 2 (by decide)
  have c₁ := left_card (A := A) (U := U) (t := t) (D := D) 1
  have c₂ := left_card (A := A) (U := U) (t := t) (D := D) 2
  have c₃ := left_card (A := A) (U := U) (t := t) (D := 10 * D) 3
  simp only [tenRoundHighA, fourthTwoH, ite_true,
    ite_eq_right (show (4 : ℕ) ≠ 3 by decide)]
  refine ⟨?_, ?_, ?_⟩
  · have h := fourth_two_left_charge (k := 3) (W := 10 * D) (d := 0)
      (count := (tenRoundHighLo A U t D 1).card + (tenRoundHighLo A U t D 2).card)
      hn hw ha hD ht hH (by decide) (by omega) (by omega) (by
        intro y hlow hu
        apply ten_high_left_pair (hsub D 1) (hsub D 2) <;> omega)
    omega
  · have h := fourth_two_left_charge (k := 4) (W := 20 * D) (d := 0)
      (count := (tenRoundHighLo A U t D 1).card + (tenRoundHighLo A U t (10 * D) 3).card)
      hn hw ha hD ht hH (by decide) (by omega) (by omega) (by
        intro y hlow hu
        apply ten_high_left_pair (hsub D 1) (hsub (10 * D) 3) <;> omega)
    omega
  · have h := fourth_two_left_charge (k := 4) (W := 20 * D) (d := 1)
      (count := 2 * (tenRoundHighLo A U t D 2).card)
      hn hw ha hD ht hH (by decide) (by omega) (by omega) (by
        intro y hlow hu
        apply ten_high_left_double (hsub D 2) <;> omega)
    omega

set_option maxHeartbeats 600000 in
private theorem fourth_two_right_pair {j W R : ℕ}
    (hn : 10 * U = 9 * V + 3 * r) (hw : U + t = V) (ha : Avoids A (10 * U))
    (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t) (hH : 1000 * (Ioc U V \ A).card ≤ D)
    (hs : S ⊆ A ∩ Icc 1 D) (hp : p = ∑ x ∈ S, x) (hu : p ≤ 3 * D)
    (h₁ : 1 * t ≤ (tenRoundHighHi A U V t D 1).card + t / 2 + 20 * D)
    (hh : j * t ≤ (tenRoundHighHi A U V t W j).card + t / 2 + 20 * D)
    (hj : j = 2 ∨ j = 3) (hW : W + 4 * D ≤ R) (hR : R ≤ 20 * D) :
    tenRoundHighB A U V t D 1 + tenRoundHighB A U V t W j + p ≤
      tenRoundHighB A U V t R (j + 1) +
        ↑(tenRoundHighEmpty A U ((j + 1) * U + t / 2 + 1) ((j + 1) * V + R)) := by
  let u := (j + 1) * U + 2 * (t / 2) + (tenRoundHighHi A U V t D 1).card +
    (tenRoundHighHi A U V t W j).card + p
  have htop : u ≤ (j + 1) * V + R := by
    have := round_high_top_bound A U V t D 1
    have := round_high_top_bound A U V t W j
    unfold u
    rcases hj with rfl | rfl <;> omega
  have hrep (y : ℕ) (hy : y ∈ Icc ((j + 1) * U + t / 2 + 1) u) : tenRoundHighSum A U y := by
    obtain ⟨hl, hyu⟩ := mem_Icc.mp hy
    by_cases hm : y + D ≤ (j + 1) * V
    · exact fourth_local_two_dense hn hD hH (j := j + 1) (by omega) (by omega) (by omega) hm
    unfold u at hyu
    apply round_high_pair_sum (hs.trans inter_subset_left)
      (fun x hx => by have := mem_Icc.mp (mem_inter.mp (hs hx)).2; omega)
      (X := tenRoundHighHi A U V t D 1) (Y := tenRoundHighHi A U V t W j)
      (a := 1 * U + t / 2) (b := j * U + t / 2) (U := 1 * V + D) (V := j * V + W)
      Subset.rfl Subset.rfl <;> rcases hj with rfl | rfl <;> omega
  have hsub : A ∩ Icc ((j + 1) * U + t / 2 + 1) u ⊆ tenRoundHighHi A U V t R (j + 1) := by
    intro y hy
    obtain ⟨hyA, hyI⟩ := mem_inter.mp hy
    have := mem_Icc.mp hyI
    exact mem_inter.mpr ⟨hyA, mem_Ioc.mpr (by omega)⟩
  have hm : u < 5 * U := by rcases hj with rfl | rfl <;> omega
  have h := ten_round_high_charge ha hm hrep hsub le_rfl htop
  unfold tenRoundHighB
  unfold u at h
  rw [Nat.add_mul j 1 t]
  omega

/-- Transfer the common low sum and one term from each of two upper pieces. -/
theorem fourth_local_two_right_transfer (hn : 10 * U = 9 * V + 3 * r) (_hr : r ≤ 2)
    (hw : U + t = V) (ha : Avoids A (10 * U)) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc U V \ A).card ≤ D)
    (hs : S ⊆ A ∩ Icc 1 D) (hp : p = ∑ x ∈ S, x) (hu : p ≤ 3 * D)
    (hhi : ∀ j ∈ Icc 1 2, j * t ≤ (tenRoundHighHi A U V t D j).card + t / 2 + 20 * D)
    (hhi3 : 3 * t ≤ (tenRoundHighHi A U V t (10 * D) 3).card + t / 2 + 20 * D) :
    tenRoundHighB A U V t D 1 + tenRoundHighB A U V t D 2 + p ≤
      tenRoundHighB A U V t (10 * D) 3 + fourthTwoK A U V t D 3 ∧
    tenRoundHighB A U V t D 1 + tenRoundHighB A U V t (10 * D) 3 + p ≤
      tenRoundHighB A U V t (20 * D) 4 + fourthTwoK A U V t D 4 := by
  have h₁ := hhi 1 (by decide)
  exact ⟨fourth_two_right_pair (R := 10 * D) hn hw ha hD ht hH hs hp hu h₁
    (hhi 2 (by decide)) (by decide) (by omega) (by omega),
    fourth_two_right_pair (R := 20 * D) hn hw ha hD ht hH hs hp hu h₁
      hhi3 (by decide) (by omega) (by omega)⟩

end Erdos361.Reciprocal
