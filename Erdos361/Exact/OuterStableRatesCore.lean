module

public import Erdos361.Exact.OuterStableData
public import Erdos361.Exact.OuterRowApproxData
import Erdos361.Reciprocal.Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lower bounds from the available rows on an outer band -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The least missing divisor lies no higher than any competing modulus.
At a prime the ramp dominates the count of the multiples alone. -/
theorem outer_stable_rates_of_rows {U : Ultrafilter ℕ} {k : ℕ} {s m : ℝ}
    (hk : 6 ≤ k) (hl : 1 / ((k : ℝ) + 1) < s) (hU : (U : Filter ℕ) ≤ atTop)
    (hd : ∀ᶠ n : ℕ in U, OuterTarget k n)
    (hrows : ∀ r : OuterRow, (∀ᶠ n : ℕ in U, r.Valid k s n) → r.slope k s ≤ m) :
    OuterStableRates U k s m := by
  have hprime (p : ℕ) (hp : p.Prime) (hlo : k + 2 ≤ p) (hhi : p ≤ outerPrimeLimit k)
      (hn : ∀ᶠ n : ℕ in U, ¬ p ∣ n) : (2 * s - 1 / ((p : ℝ) - 1)) / p ≤ m :=
    hrows (.prime p) (hn.mono fun _ h => ⟨hp, hlo, hhi, h⟩)
  have hmul (q : ℕ) (hlo : k + 2 ≤ q) (hhi : q ≤ k + 3)
      (hn : ∀ᶠ n : ℕ in U, ¬ q ∣ n) : s / q ≤ m := by
    have hcase : ∀ᶠ n : ℕ in U, leastNondivisor n = k + 2 ∨ leastNondivisor n = q := by
      filter_upwards [hd, hn, hU (eventually_gt_atTop 0)] with n ht h hn₀
      have hle : leastNondivisor n ≤ q :=
        le_of_not_gt fun hs => h (dvd_of_lt_leastNondivisor (by omega) hs)
      have hge : k + 2 ≤ leastNondivisor n := by
        by_contra! hlt
        exact leastNondivisor_not_dvd hn₀ (ht _ (by have := two_le_leastNondivisor n; omega)
          (by omega))
      omega
    obtain ⟨e, he, heq, he'⟩ : ∃ e : ℕ, k + 2 ≤ e ∧ e ≤ q ∧
        ∀ᶠ n : ℕ in U, leastNondivisor n = e := by
      rcases Ultrafilter.eventually_or.mp hcase with h | h
      · exact ⟨_, le_rfl, hlo, h⟩
      · exact ⟨_, hlo, le_rfl, h⟩
    have he₀ : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
    have hs : 0 ≤ s := (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1)).trans hl.le
    refine (div_le_div_of_nonneg_left hs he₀ (Nat.cast_le.mpr heq)).trans ?_
    by_cases hp : e.Prime
    · have hn' : ∀ᶠ n : ℕ in U, ¬ e ∣ n := by
        filter_upwards [he', hU (eventually_gt_atTop 0)] with n h hn₀
        rw [← h]
        exact leastNondivisor_not_dvd hn₀
      have hlt : 1 / ((e : ℝ) - 1) < s := by
        refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) hl
        have : (k : ℝ) + 2 ≤ e := by exact_mod_cast he
        linarith
      exact (div_le_div_of_nonneg_right (by linarith) he₀.le).trans
        (hprime e hp he (by unfold outerPrimeLimit; split <;> omega) hn')
    exact hrows (.power e) (he'.mono fun _ h => ⟨he, heq.trans hhi, hp, h⟩)
  refine ⟨?_, hmul, hprime⟩
  rcases le_total (bandJoin k) s with hj | hj
  · have hjoin : bandJoin k = bandBaseline k + 1 / ((k : ℝ) + 1) := by
      unfold bandJoin bandBaseline
      field_simp
      ring
    have h : s - 1 / ((k : ℝ) + 1) ≤ m := hrows .active (Eventually.of_forall fun _ => hj)
    exact max_le (show bandBaseline k ≤ m by linarith) h
  rw [bandBase_eq_bandBaseline_add, max_eq_left (sub_nonpos.mpr hj), add_zero]
  by_cases h : ∀ᶠ n : ℕ in U, k + 2 ∣ n
  · exact hrows .plateau (h.mono fun _ hn => ⟨hj, hn⟩)
  have h₂ := hmul (k + 2) le_rfl (by omega) (Ultrafilter.eventually_not.mpr h)
  rw [Nat.cast_add, Nat.cast_ofNat] at h₂
  rw [bandBaseline, ← div_div]
  exact (div_le_div_of_nonneg_right hl.le (by positivity)).trans h₂

end Erdos361.Reciprocal
