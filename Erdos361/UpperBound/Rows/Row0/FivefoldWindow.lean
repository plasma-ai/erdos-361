module

public import Erdos361.UpperBound.Rows.Row0.ChargedWindow
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Fivefold windows at a multiple of the minimum period -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row0

/-- A fivefold window above its target bound has one of nine quotient orders. -/
private theorem paired_rank {e r : ℕ} (he : 8 ≤ e) (hd : ¬ e ∣ 60060)
    (hr : 5 * r ≤ e + 3) (hbad : 4 * e < 19 * r) :
    (e ∈ ({8, 9, 17, 18, 23, 27, 32, 37, 47} : Finset ℕ)) ∧ 38 * r ≤ 8 * e + 19 := by
  have hhi : e ≤ 56 := by omega
  interval_cases e <;> norm_num at * <;> omega

private theorem paired_charge {e : ℕ}
    (he : e ∈ ({8, 9, 17, 18, 23, 27, 32, 37, 47} : Finset ℕ)) : windowCharge 5 e := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with h | h | h | h | h | h | h | h | h <;> subst e <;> decide +kernel

/-- Raising a cutoff below the period preserves the fivefold budget. -/
theorem fivefold_window_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a u Y : ℝ} {x : ℕ → ℕ} {g : ℕ} (hP : StandingProfile U S P a)
    (hdiv : ∀ᶠ n in U, 60060 ∣ n) (hex : 1 / 30 < P (7 / 30))
    (hlo : 11 / 1000 ≤ a) (hhi : a ≤ 2 / 45) (hg : 0 < g)
    (hx : ∀ n, x n = g * leastPositive (S n)) (hy : IsActualPeriod U S x Y)
    (haY : a ≤ Y) (hY : Y < 7 / 30) (hy₁ : ∀ᶠ n in U, x n ≤ ⌊(7 / 30 : ℝ) * n⌋₊)
    (hbudget : 5 * u ≤ 1 + Y) : windowMass P Y u ≤ 4 * Y / 19 := by
  let t := max u Y
  have hle : windowMass P Y u ≤ windowMass P Y t :=
    (Shared.windowMassBounds U S P x Y hP.toIsProfile hy).1 (le_max_left _ _)
  apply hle.trans
  by_contra! hgt
  have hb : 5 * t ≤ 1 + Y := by
    rcases le_total u Y with h | h
    · rw [show t = Y from max_eq_right h]; linarith
    · rwa [show t = u from max_eq_left h]
  obtain ⟨e, r, H⟩ := exists_charged_window (h := 5) hP hdiv hex hlo hhi hg hx hy haY hy₁
    (le_max_right u Y) (by decide) (by norm_num; exact hb) (by norm_num; linarith [hy.pos])
  have he : 8 ≤ e := by
    have hd := H.order_omits
    have he₀ := H.order_pos
    by_contra! h
    interval_cases e <;> norm_num at hd
  have hr : 5 * r ≤ e + 3 := by have := H.rank_le; have := H.rank_pos; omega
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr H.order_pos
  have hm := mul_lt_mul_of_pos_left hgt heR
  have hbad : 4 * e < 19 * r := by
    by_contra! h
    have hc : (19 : ℝ) * r ≤ 4 * e := by exact_mod_cast h
    have hp := H.packing.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg r))
    nlinarith only [hm, hp, mul_le_mul_of_nonneg_right hc hy.pos.le]
  obtain ⟨ho, hcost⟩ := paired_rank he H.order_omits hr hbad
  have hc : (38 : ℝ) * r ≤ 8 * e + 19 := by exact_mod_cast hcost
  nlinarith only [hm, H.half_zero (paired_charge ho), mul_le_mul_of_nonneg_right hc hy.pos.le]

end Erdos361.Row0
