module

public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# The size of the two progressions at a complementary reciprocal

Number the second progression by (x+n)/(k+2). Pair the two upper
endpoints in this numbering before rounding the starting point.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem complement_mixed_range {t n D p : ℕ} (ht : t ≤ D - 1) :
    ((Finset.Icc t (D - 1)).filter (fun x => p ∣ x + n)).card + (t + n) / p ≤
      (D - 1 + n) / p + 1 := by
  let Z := (Finset.Icc t (D - 1)).filter (fun x => p ∣ x + n)
  let f (x : ℕ) := (x + n) / p
  have hmaps : Set.MapsTo f Z (Finset.Icc (f t) (f (D - 1))) := by
    intro x hx
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
    exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right (Nat.add_le_add_right hl n),
      Nat.div_le_div_right (Nat.add_le_add_right hu n)⟩
  have hinj : (Z : Set ℕ).InjOn f := by
    intro x hx y hy he
    have h := congrArg (p * ·) he
    dsimp only [f] at h
    rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2,
      Nat.mul_div_cancel' (Finset.mem_filter.mp hy).2] at h
    exact Nat.add_right_cancel h
  have h := Finset.card_le_card_of_injOn f hmaps hinj
  have hle : f t ≤ f (D - 1) := Nat.div_le_div_right (Nat.add_le_add_right ht n)
  rw [Nat.card_Icc] at h
  change Z.card + f t ≤ f (D - 1) + 1
  omega

/-- The displacement below n/(k+1), rounded up in steps of k+2, pays
for every excess site over the baseline count D/(k+1). -/
theorem complement_mixed_count {k D n t : ℕ} (hk : 3 ≤ k) (hn : n = k * D)
    (ht : t ∈ Finset.Icc 1 (D - 1)) (hdiv : (k + 2) ∣ t + n) :
    (D - 1) / (k + 2) + ((Finset.Icc t (D - 1)).filter (fun x => (k + 2) ∣ x + n)).card ≤
      D / (k + 1) + (n - (k + 1) * t + (k + 1) * (k + 2) - 1) / ((k + 1) * (k + 2)) := by
  obtain ⟨ht1, htD⟩ := Finset.mem_Icc.mp ht
  have hp : 0 < k + 2 := by omega
  have hr : 0 < k + 1 := by omega
  have hsum : (D - 1) / (k + 2) + (D - 1 + n) / (k + 2) < D := by
    apply Nat.lt_of_mul_lt_mul_left (a := k + 2)
    have hD : D - 1 + 1 = D := by omega
    linarith only [hn, hD, Nat.mul_div_le (D - 1) (k + 2), Nat.mul_div_le (D - 1 + n) (k + 2)]
  have hcount := complement_mixed_range (p := k + 2) (n := n) htD
  let Z := (Finset.Icc t (D - 1)).filter (fun x => (k + 2) ∣ x + n)
  let m := (D - 1) / (k + 2) + Z.card
  let w := (k + 1) * (k + 2)
  let d := (n - (k + 1) * t + w - 1) / w
  have hm : m + (t + n) / (k + 2) ≤ D := by unfold m Z; omega
  have hd : n ≤ (k + 1) * t + w * d := by
    have h := Nat.lt_mul_div_succ (n - (k + 1) * t + w - 1) (Nat.mul_pos hr hp)
    change _ < w * (d + 1) at h
    rw [Nat.mul_add, Nat.mul_one] at h
    omega
  have hbound : (k + 1) * m ≤ D + (k + 1) * d := by
    have he := Nat.mul_div_cancel' hdiv
    unfold w at hd
    apply Nat.le_of_mul_le_mul_left _ hp
    linarith only [Nat.mul_le_mul_left ((k + 1) * (k + 2)) hm,
      congrArg ((k + 1) * ·) he, congrArg (k * ·) hn, hn, hd]
  change m ≤ D / (k + 1) + d
  apply Nat.sub_le_iff_le_add.mp
  apply (Nat.le_div_iff_mul_le hr).mpr
  rw [Nat.mul_comm, Nat.mul_sub]
  omega

end Erdos361.Reciprocal
