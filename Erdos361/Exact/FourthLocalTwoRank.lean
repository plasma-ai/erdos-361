module

public import Erdos361.Exact.TenRoundHighDefs
import all Erdos361.Exact.TenRank
import Erdos361.Exact.TenSplit
import Erdos361.Exact.RestrictedSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Rank bounds in the four bands below the midpoint

On the lower sides reserve the first rank of band four and use
the other three bands to complete the target. On the upper sides
the three bands above the first complete the sum of the low terms.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

variable {A S : Finset ℕ} {U V t r D p : ℕ}

set_option maxHeartbeats 600000 in
/-- The partitions 1+2+3+4 and ten ones bound the lower shifts. -/
theorem fourth_local_two_left_rank (hn : 10 * U = 9 * V + 3 * r) (hr : r ≤ 2)
    (hw : U + t = V) (ha : Avoids A (10 * U)) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hlo : ∀ j ∈ Icc 1 2, t / 2 ≤ (tenRoundHighLo A U t D j).card + 20 * D)
    (hlo3 : t / 2 ≤ (tenRoundHighLo A U t (10 * D) 3).card + 20 * D)
    (hlo4 : t / 2 ≤ (tenRoundHighLo A U t (20 * D) 4).card + 20 * D) :
    tenRoundHighA A U t D 1 + tenRoundHighA A U t D 2 +
      tenRoundHighA A U t (10 * D) 3 + tenRoundHighA A U t (20 * D) 4 ≤ 3 ∧
    10 * tenRoundHighA A U t D 1 ≤ 54 := by
  have hX : tenRoundHighLo A U t D 1 ⊆ Icc (1 * U - D) (1 * U + t / 2) := inter_subset_right
  have hY : tenRoundHighLo A U t D 2 ⊆ Icc (2 * U - D) (2 * U + t / 2) := inter_subset_right
  have hZ : tenRoundHighLo A U t (10 * D) 3 ⊆ Icc (3 * U - 10 * D) (3 * U + t / 2) :=
    inter_subset_right
  have hW : tenRoundHighLo A U t (20 * D) 4 ⊆ Icc (4 * U - 20 * D) (4 * U + t / 2) :=
    inter_subset_right
  have hx := hlo 1 (by decide)
  have hy := hlo 2 (by decide)
  have cx := card_le_card hX
  have cy := card_le_card hY
  have cz := card_le_card hZ
  have cw := card_le_card hW
  rw [Nat.card_Icc] at cx cy cz cw
  unfold tenRoundHighA
  constructor
  · by_contra! h
    obtain ⟨T, ht', _, lt', ut'⟩ := rank_prefix (i := 1) hW (by omega) (by omega)
    obtain ⟨P, hp, Q, hq, R, hr', _, _, _, heq⟩ := ten_rank (i := 1) (j := 1) (k := 1)
      (s := 10 * U - ∑ x ∈ T, x) hX hY hZ (by omega) (by omega) (by omega)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
      (by clear hx hy hlo hlo3 hlo4 cx cy cz cw ut' h; omega)
    have h₁ (x : ℕ) (h : x ∈ P) := mem_Icc.mp (hX (hp h))
    have h₂ (x : ℕ) (h : x ∈ Q) := mem_Icc.mp (hY (hq h))
    have h₃ (x : ℕ) (h : x ∈ R) := mem_Icc.mp (hZ (hr' h))
    have h₄ (x : ℕ) (h : x ∈ T) := mem_Icc.mp (hW (ht' h))
    apply ten_no_sum ha (hp.trans inter_subset_left) (hq.trans inter_subset_left)
      (hr'.trans inter_subset_left) (ht'.trans inter_subset_left)
      (fun x m y l => by have := h₁ x m; have := h₂ y l; omega)
      (fun x m y l => by have := h₁ x m; have := h₃ y l; omega)
      (fun x m y l => by have := h₁ x m; have := h₄ y l; omega)
      (fun x m y l => by have := h₂ x m; have := h₃ y l; omega)
      (fun x m y l => by have := h₂ x m; have := h₄ y l; omega)
      (fun x m y l => by have := h₃ x m; have := h₄ y l; omega)
    omega
  · by_contra! h
    have hsub : tenRoundHighLo A U t D 1 ⊆ Icc 1 (1 * U + t / 2) := fun x hx =>
      mem_Icc.mpr ⟨by have := mem_Icc.mp (hX hx); omega, (mem_Icc.mp (hX hx)).2⟩
    obtain ⟨P, hp, _, heq⟩ := exists_restricted_sum (j := 10) (s := 10 * U) hsub
      (by decide) (by omega) (by omega) (by
        intro B hB hcard
        have hsum := sum_le_sum (s := B) (f := fun _ => 1 * U - D) (g := fun x => x)
          fun x hx => (mem_Icc.mp (hX (hB hx))).1
        rw [sum_const, smul_eq_mul, hcard] at hsum
        omega)
    exact ha P (mem_powerset.mpr (hp.trans inter_subset_left)) heq

/-- The partition 2+3+4 reserves all the low terms. The difference
between the three upper endpoints and the target is exactly 3r. -/
theorem fourth_local_two_right_rank (hn : 10 * U = 9 * V + 3 * r) (hr : r ≤ 2)
    (hw : U + t = V) (ha : Avoids A (10 * U)) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hs : S ⊆ A ∩ Icc 1 D) (hp : p = ∑ x ∈ S, x) (hu : p ≤ 3 * D)
    (hhi : ∀ j ∈ Icc 1 2, j * t ≤ (tenRoundHighHi A U V t D j).card + t / 2 + 20 * D)
    (hhi3 : 3 * t ≤ (tenRoundHighHi A U V t (10 * D) 3).card + t / 2 + 20 * D)
    (hhi4 : 4 * t ≤ (tenRoundHighHi A U V t (20 * D) 4).card + t / 2 + 20 * D) :
    tenRoundHighB A U V t D 2 + tenRoundHighB A U V t (10 * D) 3 +
      tenRoundHighB A U V t (20 * D) 4 + p + 1 ≤ 3 * (r : ℤ) := by
  have hY : tenRoundHighHi A U V t D 2 ⊆ Ioc (2 * U + t / 2) (2 * V + D) := inter_subset_right
  have hZ : tenRoundHighHi A U V t (10 * D) 3 ⊆ Ioc (3 * U + t / 2) (3 * V + 10 * D) :=
    inter_subset_right
  have hW : tenRoundHighHi A U V t (20 * D) 4 ⊆ Ioc (4 * U + t / 2) (4 * V + 20 * D) :=
    inter_subset_right
  have hy := hhi 2 (by decide)
  unfold tenRoundHighB
  by_contra! h
  obtain ⟨Q, hq, R, hr', T, ht', _, _, _, heq⟩ :=
    ten_rank_high (i := 1) (j := 1) (k := 1) (s := 10 * U - p) hY hZ hW (by decide)
      (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h₁ (x : ℕ) (h : x ∈ S) := mem_Icc.mp (mem_inter.mp (hs h)).2
  have h₂ (x : ℕ) (h : x ∈ Q) := mem_Ioc.mp (hY (hq h))
  have h₃ (x : ℕ) (h : x ∈ R) := mem_Ioc.mp (hZ (hr' h))
  have h₄ (x : ℕ) (h : x ∈ T) := mem_Ioc.mp (hW (ht' h))
  apply ten_no_sum ha (hs.trans inter_subset_left) (hq.trans inter_subset_left)
    (hr'.trans inter_subset_left) (ht'.trans inter_subset_left)
    (fun x m y l => by have := h₁ x m; have := h₂ y l; omega)
    (fun x m y l => by have := h₁ x m; have := h₃ y l; omega)
    (fun x m y l => by have := h₁ x m; have := h₄ y l; omega)
    (fun x m y l => by have := h₂ x m; have := h₃ y l; omega)
    (fun x m y l => by have := h₂ x m; have := h₄ y l; omega)
    (fun x m y l => by have := h₃ x m; have := h₄ y l; omega)
  omega

end Erdos361.Reciprocal
