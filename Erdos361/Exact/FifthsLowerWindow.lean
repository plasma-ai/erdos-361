module

public import Erdos361.Exact.FifthsCounts
import all Erdos361.Exact.FifthsLower
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr

/-!
# The two band constructions at moving cutoffs near two fifths

At a deficit of three sites, shorten the second band. From a deficit
of four onward, include the third low site. In the reflected column
the construction at three fifths still fits when the prefix shrinks.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- For an extra low site compare each term to its label times
6t - 2. The low sites contribute six and the two largest first-band
sites contribute three more, one short of the required ten. -/
private theorem fifths_short_avoids {t N e : ℕ} (ht : 2 ≤ t) (he : e ≤ 1)
    (hN : N + 2 + 2 * e ≤ 12 * t) :
    Avoids (fifthsBands t (2 + e) (10 * t) N 0) (30 * t) := by
  intro B hB hs
  have hlabel (x : ℕ) (hx : x ∈ B) : ∃ j : ℕ,
      j * (15 * t + 1) ≤ 3 * x + (if x = 5 * t then 1 else 0) +
        (if x = 10 * t then 2 else 0) ∧
      x ≤ j * (6 * t - 1 - e) + (if x = 1 then 1 else 0) + (if x = 2 then 2 else 0) +
        (if x = 3 then 3 * e else 0) + (if x = 6 * t then 1 + e else 0) +
        (if x = 6 * t - 1 then e else 0) := by
    have h := mem_powerset.mp hB hx
    simp only [fifthsBands, mem_union, mem_Icc] at h
    rcases h with ((h | h) | h) | h
    · have : x ≤ (if x = 1 then 1 else 0) + (if x = 2 then 2 else 0) +
          (if x = 3 then 3 * e else 0) := by split_ifs <;> omega
      exact ⟨0, by omega⟩
    · have hlo : 15 * t + 1 ≤ 3 * x + (if x = 5 * t then 1 else 0) := by split <;> omega
      have hhi : x ≤ 6 * t - 1 - e + (if x = 6 * t then 1 + e else 0) +
          (if x = 6 * t - 1 then e else 0) := by split_ifs <;> omega
      exact ⟨1, by omega⟩
    · have : 2 * (15 * t + 1) ≤ 3 * x + (if x = 10 * t then 2 else 0) := by split <;> omega
      exact ⟨2, by omega⟩
    · omega
  choose! j hj using hlabel
  have h₅ : ∑ x ∈ B, j x ≤ 5 := by
    have h := sum_le_sum (fun x hx => (hj x hx).1)
    simp only [sum_add_distrib, ← sum_mul, ← mul_sum B (fun x => x) 3, sum_ite_eq', hs] at h
    have h' : (∑ x ∈ B, j x) * (15 * t + 1) ≤ 3 * (30 * t) + 1 + 2 := by
      apply h.trans
      gcongr <;> split <;> omega
    by_contra! hh
    have := Nat.mul_le_mul_right (15 * t + 1) hh
    omega
  have h := sum_le_sum (fun x hx => (hj x hx).2)
  simp only [sum_add_distrib, ← sum_mul, sum_ite_eq', hs] at h
  have h' : 30 * t ≤ 5 * (6 * t - 1 - e) + 1 + 2 + 3 * e + (1 + e) + e := by
    apply h.trans
    gcongr <;> split <;> omega
  omega

/-- The two band entries give lower bounds with the two different
losses at a truncated endpoint. -/
theorem fifths_band_lower {n N : ℕ} (hd : 30 ∣ n) (hn : 10 ^ 20 ≤ n)
    (hl : 2 * n / 5 ≤ N + n / 100000) (hu : N + n / 100000 ≤ n / 2) :
    fifthsBandLow N n ≤ intervalMaximumSize N n ∧
      fifthsBandHigh N n ≤ intervalMaximumSize (n - N - 1) n := by
  obtain ⟨t, rfl⟩ := hd
  constructor
  · by_cases hN : 12 * t - 2 ≤ N
    · have := fifths_base (t := t) (by omega) hN
      unfold fifthsBandLow
      split_ifs <;> omega
    let e := if N + 3 = 12 * t then 0 else 1
    have he : e ≤ 1 := by unfold e; split <;> omega
    have hA := fifths_short_avoids (t := t) (N := N) (by omega) he
      (by unfold e; split <;> omega)
    have := fifths_count (N := N) (by omega) (by omega) (by omega)
      (by omega) le_rfl (by omega) hA
    unfold e at *
    unfold fifthsBandLow
    split_ifs at * <;> omega
  · by_cases hN : 12 * t ≤ N
    · have := fifths_reflected (t := t) (M := 30 * t - N - 1) (z := 0)
        (by omega) (by decide) (by omega) (by omega)
      unfold fifthsBandHigh
      omega
    have hM : 18 * t ≤ 30 * t - N - 1 := by omega
    have h := fifths_reflected (t := t) (M := 18 * t) (z := 1)
      (by omega) le_rfl (by omega) (by omega)
    have := h.trans (intervalMaximumSize_le fun A hA ha =>
      le_intervalMaximumSize (hA.trans (Icc_subset_Icc le_rfl hM)) ha)
    unfold fifthsBandHigh
    omega

end Erdos361.Reciprocal
