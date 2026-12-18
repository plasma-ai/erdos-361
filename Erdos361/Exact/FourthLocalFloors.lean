module

public import Erdos361.Exact.FinalSwitchFloors
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The reflected prime counts and the four ties on the fourth band

Reflect the first three remainders and keep the later ones.
Together they represent all residues once, since the step is a unit.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem fourth_ramp_residues {p w N : ℕ} (hp : 0 < p) (hc : Nat.Coprime p w)
    (hl : 2 * w ≤ N) (hu : N < 3 * w) :
    (∑ i ∈ range p, if i < 3 then p - 1 - (N - i * w) % p else (i * w - N - 1) % p) =
      ∑ i ∈ range p, i := by
  let r (i : ℕ) := if i < 3 then p - 1 - (N - i * w) % p else (i * w - N - 1) % p
  have hmod (i : ℕ) : r i + (N + 1) ≡ i * w [MOD p] := by
    unfold r
    split_ifs with hi
    · have hle := (Nat.mul_le_mul_right w (show i ≤ 2 by omega)).trans hl
      have hb := Nat.mod_lt (N - i * w) hp
      have h := ((Nat.mod_modEq (N - i * w) p).symm.add_left
        (p - 1 - (N - i * w) % p)).add_right (i * w + 1)
      rw [show p - 1 - (N - i * w) % p + (N - i * w) + (i * w + 1) =
            p - 1 - (N - i * w) % p + (N + 1) by omega,
          show p - 1 - (N - i * w) % p + (N - i * w) % p + (i * w + 1) =
            p + i * w by omega] at h
      exact h.trans (by simp [Nat.ModEq])
    · have hlt := hu.trans_le (Nat.mul_le_mul_right w (show 3 ≤ i by omega))
      have h := (Nat.mod_modEq (i * w - N - 1) p).add_right (N + 1)
      rwa [show i * w - N - 1 + (N + 1) = i * w by omega] at h
  have hinj : Set.InjOn r (range p) := by
    intro i hi j hj heq
    have h := hmod i
    rw [heq] at h
    exact (Nat.ModEq.cancel_right_of_coprime hc (h.symm.trans (hmod j))).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have himage : (range p).image r = range p := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injOn hinj])
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    rw [mem_range]
    unfold r
    split_ifs
    · omega
    · exact Nat.mod_lt _ hp
  calc
    ∑ i ∈ range p, r i = ∑ x ∈ (range p).image r, x := by rw [sum_image hinj]
    _ = ∑ i ∈ range p, i := by rw [himage]

private theorem fourth_ramp_balance {p w N : ℕ} (hp : 0 < p) (hc : Nat.Coprime p w)
    (hl : 2 * w ≤ N) (hu : N < 3 * w) :
    (∑ i ∈ range p, i) + p * (N + 1) +
        (∑ i ∈ range p, if i < 3 then 0 else
          p * (((p - 1) * w - N - 1 - (p - 1 - i) * w) / p)) =
      (∑ i ∈ range p, i * w) +
        (∑ i ∈ range p, if i < 3 then p * ((N - i * w) / p) + p else 0) := by
  have hterm (i : ℕ) (hi : i ∈ range p) :
      (if i < 3 then p - 1 - (N - i * w) % p else (i * w - N - 1) % p) + (N + 1) +
          (if i < 3 then 0 else p * (((p - 1) * w - N - 1 - (p - 1 - i) * w) / p)) =
        i * w + (if i < 3 then p * ((N - i * w) / p) + p else 0) := by
    split_ifs with h
    · have hle := (Nat.mul_le_mul_right w (show i ≤ 2 by omega)).trans hl
      have hb := Nat.mod_lt (N - i * w) hp
      have hsum := Nat.mod_add_div (N - i * w) p
      omega
    · have hlt := hu.trans_le (Nat.mul_le_mul_right w (show 3 ≤ i by omega))
      have hle := Nat.mul_le_mul_right w (show i ≤ p - 1 by rw [mem_range] at hi; omega)
      rw [show (p - 1) * w - N - 1 - (p - 1 - i) * w = i * w - N - 1 by
        rw [Nat.sub_mul (p - 1) i w]; omega]
      have hsum := Nat.mod_add_div (i * w - N - 1) p
      omega
  have h := sum_congr rfl hterm
  simpa only [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_add,
    fourth_ramp_residues hp hc hl hu] using h

theorem fourth_ramp_eleven_high {n N : ℕ} (hd : 420 ∣ n) (hp : ¬ 11 ∣ n)
    (hl : 2 * (n / 10) ≤ N) (hu : N < 3 * (n / 10)) :
    finalRampCount 11 7 (n - N - 1) n + 4 =
      n / 2 - N + finalRampCount 11 2 N n + 1 := by
  have hc : Nat.Coprime 11 (n / 10) := by
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11)).mpr
    intro h
    exact hp (by rw [← show 10 * (n / 10) = n by omega]; exact dvd_mul_of_dvd_right h _)
  have h := fourth_ramp_balance (by decide) hc hl hu
  have hhalf : n / 2 - N + N = 5 * (n / 10) := by omega
  have hstep : 10 * (n / 10) = n := by omega
  norm_num [finalRampCount, sum_range_succ, hstep] at h ⊢
  linarith only [h, hhalf, hstep]

theorem fourth_ramp_thirteen_high {n N : ℕ} (hd : 4620 ∣ n) (hp : ¬ 13 ∣ n)
    (hl : 2 * (n / 12) ≤ N) (hu : N < 3 * (n / 12)) :
    finalRampCount 13 9 (n - N - 1) n + 5 =
      n / 2 - N + finalRampCount 13 2 N n + 1 := by
  have hc : Nat.Coprime 13 (n / 12) := by
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 13)).mpr
    intro h
    exact hp (by rw [← show 12 * (n / 12) = n by omega]; exact dvd_mul_of_dvd_right h _)
  have h := fourth_ramp_balance (by decide) hc hl hu
  have hhalf : n / 2 - N + N = 6 * (n / 12) := by omega
  have hstep : 12 * (n / 12) = n := by omega
  norm_num [finalRampCount, sum_range_succ, hstep] at h ⊢
  linarith only [h, hhalf, hstep]

theorem fourth_ramp_eleven_left {n N : ℕ} (hd : 420 ∣ n)
    (hl : 2 * n ≤ 9 * (N + 1)) (hu : 9 * N ≤ 2 * n) :
    finalRampCount 11 2 N n ≤ n / 30 := by
  norm_num [finalRampCount, sum_range_succ]
  omega

theorem fourth_ramp_eleven_right {n N : ℕ} (hd : 420 ∣ n)
    (hl : 19 * n ≤ 80 * (N + 1)) (hu : 80 * N ≤ 19 * n) :
    finalRampCount 11 2 N n ≤ N - n / 5 := by
  norm_num [finalRampCount, sum_range_succ]
  omega

theorem fourth_ramp_thirteen_left {n N : ℕ} (hd : 4620 ∣ n)
    (hl : 41 * n ≤ 180 * (N + 1)) (hu : 180 * N ≤ 41 * n) :
    finalRampCount 13 2 N n ≤ n / 30 := by
  norm_num [finalRampCount, sum_range_succ]
  omega

theorem fourth_ramp_thirteen_right {n N : ℕ} (hd : 4620 ∣ n)
    (hl : 47 * n ≤ 200 * (N + 1)) (hu : 200 * N ≤ 47 * n) :
    finalRampCount 13 2 N n ≤ N - n / 5 := by
  norm_num [finalRampCount, sum_range_succ]
  omega

end Erdos361.Reciprocal
