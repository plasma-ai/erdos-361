module

public import Erdos361.Exact.HalfExact

/-!
# Interval counts between four ninths and one half

The number of holes allowed above n / 3 depends on the distance from
four ninths. The same prefix test works for the reflected cutoff.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Enough room for the missing terms when counting at either endpoint. -/
def HalfMiddleDense (N n : ℕ) (A : Finset ℕ) : Prop :=
  4 * n + 18 * ((Ioc (n / 3) N \ A).card + 1) ≤ 9 * N

theorem HalfMiddleDense.mono {A B : Finset ℕ} {N n : ℕ}
    (hd : HalfMiddleDense N n A) (hAB : A ⊆ B) : HalfMiddleDense N n B := by
  have h := card_le_card (sdiff_subset_sdiff (Subset.refl (Ioc (n / 3) N)) hAB)
  unfold HalfMiddleDense at hd ⊢
  omega

theorem half_middle_lower {N n : ℕ} (h6 : 6 ∣ n) (hl : 4 * n < 9 * N) (hu : 2 * N < n) :
    N - n / 3 + 1 + triangularInverse (n - 2 * N) ≤ intervalMaximumSize N n := by
  let L := triangularInverse (n - 2 * N)
  have ht : L * (L + 1) / 2 ≤ n - 2 * N := (triangularInverse_spec _).1
  have hsmall : L < n / 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left L (show 2 ≤ L + 1 by omega)
    omega
  simpa only [min_eq_left (show N ≤ n / 2 by omega)] using
    half_interval_lower (M := N) h6 (by omega) hsmall ht

theorem half_middle_lower_high {N n : ℕ} (h6 : 6 ∣ n) (hl : 4 * n < 9 * N)
    (hu : 2 * N < n) : n / 6 + 1 ≤ intervalMaximumSize (n - N - 1) n := by
  have hn : 0 < n := by omega
  exact half_interval_lower_of_ge_half h6 hn (by omega)

private theorem half_middle_bound {A : Finset ℕ} {M N n : ℕ}
    (h6 : 6 ∣ n) (hu : 2 * N < n) (hl : N ≤ M) (hr : M ≤ n - N - 1)
    (hA : A ⊆ Icc 1 M) (ha : Avoids A n) (hd : HalfMiddleDense N n A) :
    A.card ≤ min M (n / 2) - n / 3 + 1 + triangularInverse (n - 2 * M) := by
  let H := (Ioc (n / 3) N \ A).card
  change 4 * n + 18 * (H + 1) ≤ 9 * N at hd
  have hs := card_sdiff_add_card_inter (Ioc (n / 3) N) A
  rw [Nat.card_Ioc, inter_comm] at hs
  have hH : H = N - n / 3 - (A ∩ Ioc (n / 3) N).card := by unfold H; omega
  exact half_interval_upper h6 (by omega) hA ha hH rfl rfl (by omega) (by omega)
    (by omega) (triangularInverse_spec _).2

theorem half_middle_upper {A : Finset ℕ} {N n : ℕ} (h6 : 6 ∣ n) (hu : 2 * N < n)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n) (hd : HalfMiddleDense N n A) :
    A.card ≤ N - n / 3 + 1 + triangularInverse (n - 2 * N) := by
  simpa only [min_eq_left (show N ≤ n / 2 by omega)] using
    half_middle_bound h6 hu le_rfl (by omega) hA ha hd

theorem half_middle_upper_high {A : Finset ℕ} {N n : ℕ} (h6 : 6 ∣ n) (hu : 2 * N < n)
    (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n) (hd : HalfMiddleDense N n A) :
    A.card ≤ n / 6 + 1 := by
  have h := half_middle_bound h6 hu (by omega) le_rfl hA ha hd
  rw [show n - 2 * (n - N - 1) = 0 by omega,
    show triangularInverse 0 = 0 by simp [triangularInverse]] at h
  omega

end Erdos361.Reciprocal
