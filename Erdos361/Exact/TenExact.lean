module

public import Erdos361.Exact.TenCount
public import Erdos361.Exact.TenLower
import Erdos361.Exact.TenProfile
public import Erdos361.Exact.TenStability
import Mathlib.Algebra.Order.Floor.Semifield

/-! # Exact maximum at three tenths for multiples of 4620 -/

@[expose] public section

open Filter Finset

namespace Erdos361.Reciprocal

/-- A bound on the missing sites of the first band is sufficient by itself. -/
theorem ten_round_upper {U V t r D : ℕ} {A : Finset ℕ}
    (hn : 10 * V = 11 * U + r) (hrem : r ≤ 10) (hw : U + t = V)
    (hA : A ⊆ Icc 1 (3 * V)) (ha : Avoids A (10 * V)) (hD : 1200 ≤ D)
    (ht : 100 * D ≤ t) (hH : 1000 * (Ioc U V \ A).card ≤ D) :
    A.card ≤ (6 * V + 56) / 11 := by
  rcases le_or_gt (6 * t) A.card with hsize | hsize
  · obtain ⟨E, X, Y, Z, R, S, T, he, hx, hy, hz, hr, hs, ht', cx, cy, cz, cr, cs, ct, hc⟩ :=
      ten_split hn hrem hw hA ha hD ht hH hsize
    have hleft := ten_left hn hrem hw ha hD ht hx hy hz cx cy cz
    have hright := ten_right hn hrem hw ha hD ht he hr hs ht' cr cs ct
    omega
  · omega

theorem ten_upper {t D : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 (33 * t))
    (ha : Avoids A (110 * t)) (hD : 1200 ≤ D) (ht : 100 * D ≤ t)
    (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D) : A.card ≤ 6 * t + 5 := by
  have h := ten_round_upper (U := 10 * t) (V := 11 * t) (r := 0) (by omega) (by decide)
    (by omega) (by rwa [show 3 * (11 * t) = 33 * t by omega])
    (by rwa [show 10 * (11 * t) = 110 * t by omega]) hD ht hH
  omega

/-- The density transfer supplies enough room for any fixed separation factor. -/
theorem ten_stable (k : ℕ) :
    ∀ᶠ n in atTop, 4620 ∣ n → ∀ t : ℕ, n = 110 * t → ∀ A ⊆ Icc 1 (33 * t),
      Avoids A n → 6 * t ≤ A.card →
      ∃ D : ℕ, 1200 ≤ D ∧ k * D ≤ t ∧ 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D := by
  filter_upwards [ten_stability_of_profile ten_profile (110 * k * 1000),
    eventually_ge_atTop (110 * (k * 1200))] with n h hn
  intro hd t he A hA ha hs
  subst n
  have hc := h hd A (by simpa only [show 3 * (110 * t) / 10 = 33 * t by omega] using hA)
    ha (by omega)
  rw [show 110 * t / 11 = 10 * t by omega, show 110 * t / 10 = 11 * t by omega] at hc
  refine ⟨max 1200 (1000 * (Ioc (10 * t) (11 * t) \ A).card), le_max_left _ _, ?_,
    le_max_right _ _⟩
  rw [Nat.mul_assoc 110, Nat.mul_assoc 110, Nat.mul_assoc k] at hc
  rcases max_choice 1200 (1000 * (Ioc (10 * t) (11 * t) \ A).card) with he | he <;>
    rw [he] <;> omega

theorem ten_exact :
    ∀ᶠ n in atTop, 4620 ∣ n → intervalMaximumSize (3 * n / 10) n = 3 * n / 55 + 5 := by
  filter_upwards [ten_stable 100, eventually_ge_atTop 110] with n hs hn
  intro hd
  have h110 := (by decide : 110 ∣ 4620).trans hd
  refine le_antisymm (intervalMaximumSize_le ?_) (ten_lower h110 hn)
  intro A hA ha
  obtain ⟨t, rfl⟩ := h110
  rw [show 3 * (110 * t) / 10 = 33 * t by omega] at hA
  rw [show 3 * (110 * t) / 55 = 6 * t by omega]
  by_cases h : 6 * t ≤ A.card
  · obtain ⟨D, hD, ht, hH⟩ := hs hd t rfl A hA ha h
    exact ten_upper hA ha hD ht hH
  · omega

theorem maximumSizeReal_three_tenths :
    ∀ᶠ n in atTop, 4620 ∣ n → maximumSizeReal (3 / 10) n = 3 * n / 55 + 5 := by
  filter_upwards [ten_exact] with n hn
  intro h
  have he : ⌊(3 / 10 : ℝ) * n⌋₊ = 3 * n / 10 := by
    rw [div_mul_eq_mul_div]
    simpa using Nat.floor_div_eq_div (K := ℝ) (3 * n) 10
  change intervalMaximumSize ⌊(3 / 10 : ℝ) * n⌋₊ n = _
  rw [he, hn h]

end Erdos361.Reciprocal
