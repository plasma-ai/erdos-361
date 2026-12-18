module

public import Erdos361.Exact.ComplementValue
public import Erdos361.Exact.ComplementShapes
import Erdos361.Exact.ComplementMultiples
import Erdos361.Exact.ComplementMixed
import Erdos361.Exact.BandHighUpper
import Erdos361.Exact.OuterPairs
import Mathlib.Tactic.Linarith

/-!
# Complementary reciprocals when every integer through k divides n

For n = kD, the strict cutoff is n-D-1 and the inclusive cutoff is
n-D. A common witness and a single upper bound suffice for both.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

private theorem complement_interval {k n D : ℕ} {A : Finset ℕ}
    (hk : 3 ≤ k) (hn : n = k * D) (he : 2 ∣ n) (hD : 0 < D)
    (hA : A ⊆ Finset.Icc 1 (n - D)) (ha : Avoids A n)
    (hh : k * (k + 1) * ((k + 1) ^ 5 + (k + 1)) *
      ((Finset.Ioc (n / (k + 1)) (D - 1) \ A).card + 1) ≤ n) :
    A.card ≤ n / 2 - complementStart k n + 1 := by
  let H := (Finset.Ioc (n / (k + 1)) (D - 1) \ A).card
  let B := (k + 1) ^ 5 * (H + 1) + (k + 1)
  have hn3 : 3 * D ≤ n := (Nat.mul_le_mul_right D hk).trans_eq hn.symm
  have hscale : (k + 1) * B ≤ D := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
    rw [← hn, ← Nat.mul_assoc]
    apply le_trans _ hh
    rw [Nat.mul_assoc (k * (k + 1)), Nat.add_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos H)) _)
  have hbound : B + n / (k + 1) ≤ D := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k + 1 by omega)
    linarith only [hscale, Nat.mul_div_le n (k + 1), hn]
  have hkD : k * (D - 1) = n - k := by rw [Nat.mul_sub, Nat.mul_one, hn]
  have hm : n - (D - 1) - 1 = n - D := by omega
  apply band_high_upper (N := D - 1) (u := n / (k + 1)) hk rfl
    (Nat.mul_div_cancel' he).symm (by omega) rfl (by rwa [hm]) ha
  change (k + 1) ^ 5 * (H + 1) + n / (k + 1) + (n - k * (D - 1)) ≤ D - 1
  unfold B at hbound
  omega

private theorem complement_upper {k : ℕ} (hk : 3 ≤ k) :
    ∀ᶠ n in atTop, k < leastNondivisor n →
      intervalMaximumSize (n - n / k) n ≤ n / 2 - complementStart k n + 1 := by
  obtain ⟨K₁, _, hm⟩ := complement_multiples hk
  obtain ⟨K₂, _, hp⟩ := complement_mixed hk
  let K₀ := k * (k + 1) * ((k + 1) ^ 5 + (k + 1))
  let K := K₀ + K₁ + K₂
  filter_upwards [complement_shapes hk K, eventually_ge_atTop k] with n hshape hlarge
  intro hq
  let D := n / k
  have hn : n = k * D := (Nat.mul_div_cancel' (dvd_of_lt_leastNondivisor (by omega) hq)).symm
  have he : 2 ∣ n := dvd_of_lt_leastNondivisor (by decide) (by omega)
  have hD : 0 < D := Nat.div_pos hlarge (by omega)
  have hn3 : 3 * D ≤ n := (Nat.mul_le_mul_right D hk).trans_eq hn.symm
  have hv := complement_value hk hn
  apply intervalMaximumSize_le
  intro A hA ha
  by_contra! hbad
  let C := A ∩ Finset.Icc 1 (D - 1)
  have hC : C ⊆ Finset.Icc 1 D :=
    Finset.inter_subset_right.trans (Finset.Icc_subset_Icc_right (Nat.sub_le _ _))
  have hav : Avoids C n := fun B hB =>
    ha B (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hB).trans Finset.inter_subset_left))
  have hcard : D / (k + 1) ≤ C.card := by
    have h := outer_pairs (N := D - 1) (by omega)
      (show A ⊆ Finset.Icc 1 (n - (D - 1) - 1) by
        rw [show n - (D - 1) - 1 = n - D by omega]
        exact hA) ha
    unfold C
    omega
  have htransfer {B F : Finset ℕ} {L : ℕ} (hL : L ≤ K) (hBF : B ⊆ F)
      (hh : K * ((F \ C).card + 1) ≤ n) : L * ((B \ A).card + 1) ≤ n := by
    have hsub : B \ A ⊆ F \ C := Finset.sdiff_subset_sdiff hBF Finset.inter_subset_left
    exact (Nat.mul_le_mul hL (Nat.succ_le_succ (Finset.card_le_card hsub))).trans hh
  cases hshape hq C hC hav hcard with
  | interval hh =>
    exact hbad.not_ge (complement_interval hk hn he hD hA ha
      (htransfer (show K₀ ≤ K by unfold K; omega)
        (Finset.Ioc_subset_Ioc_right (Nat.sub_le D 1)) hh))
  | multiples hh =>
    have h := hm hn hq hA ha ((Nat.mul_le_mul_right _ (show K₁ ≤ K by unfold K; omega)).trans hh)
    omega
  | mixed hcop hh hnear =>
    have hK : K₂ ≤ K := by unfold K; omega
    have h := hp hn he hcop hA ha (htransfer hK (Finset.Subset.refl _) hh)
      (htransfer hK (Finset.Subset.refl _) hnear)
    omega

/-- For every fixed k at least three, both critical endpoints have the
same eventual optimum, including the correction for odd order. -/
theorem complement_critical {k : ℕ} (hk : 3 ≤ k) :
    ∀ᶠ n in atTop, k < leastNondivisor n →
      ∀ M : ℕ, n - n / k - 1 ≤ M → M ≤ n - n / k →
        intervalMaximumSize M n =
          n / 2 - n / k + 1 + n / k / (k + 1) + complementBonus k n := by
  filter_upwards [complement_upper hk, eventually_ge_atTop (10 * (k + 1) * k)] with n hu hn
  intro hq M hlo hhi
  have hd : n = k * (n / k) :=
    (Nat.mul_div_cancel' (dvd_of_lt_leastNondivisor (by omega) hq)).symm
  have he : 2 ∣ n := dvd_of_lt_leastNondivisor (by decide) (by omega)
  have hD : 10 * (k + 1) ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).mpr hn
  rw [← complement_value hk hd]
  refine le_antisymm (le_trans ?_ (hu hq)) (le_trans (complement_lower hk hd he hD) ?_)
  · exact intervalMaximumSize_le fun _ hA ha =>
      le_intervalMaximumSize (hA.trans (Finset.Icc_subset_Icc_right hhi)) ha
  · exact intervalMaximumSize_le fun _ hA ha =>
      le_intervalMaximumSize (hA.trans (Finset.Icc_subset_Icc_right hlo)) ha

end Erdos361.Reciprocal
