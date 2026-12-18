module

public import Erdos361.UpperBound.Rows.Row2.TripledCore
public import Erdos361.UpperBound.Rows.Row20.ShortTripledDeep19

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The order-nineteen comparison at the fixed Row 2 rate -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row2

open A15 Shared

private theorem order19_height_eq {k : ℕ} (hk : 0 < k) :
    (tripledHeight 19 k : ℝ) = (k : ℝ) * Row20.Deep19.oneCopyHeight := by
  have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have hf : tripledFiberRate 19 = (901 / 500 : ℚ) := by norm_num [tripledFiberRate]
  have hfit : (1 : ℚ) ≤ (k : ℚ) * (2 * (901 / 500) - 2) := by norm_num; linarith only [hk']
  have h : tripledHeight 19 k = (k : ℚ) * Row20.Deep19.oneCopyHeight := by
    unfold tripledHeight
    simp only [hf, ite_eq_left hfit]
    have hbase : (1 / 3 : ℚ) + (1 / 3 - 901 / 500) * (414127999 / 32541250000) = Row20.Deep19.oneCopyHeight := by
      norm_num [Row20.Deep19.oneCopyHeight]
    rw [hbase, max_eq_right]
    norm_num [Row20.Deep19.oneCopyHeight]
    linarith only [hk']
  exact_mod_cast h

/-- At the fixed Row 2 rate, the saturated order-nineteen actual quotient
supplies the checked tail heights and satisfies the pair cap. -/
theorem order19_profile_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} {T V : ℕ → ℕ} (hP : StandingProfile U S P a)
    (hmin : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (ha : shortEnd ≤ a) (haU : a ≤ highStart) (hbudget : 3 * (t + u) ≤ 1 + a)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 u))
    (hzT : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
      U (𝓝 (windowMass P a t)))
    (hzV : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (V n)).card : ℝ) / n)
      U (𝓝 (windowMass P a u)))
    (hQ : ∀ᶠ n : ℕ in U, ActualTripledQuotient (S n) n (leastPositive (S n)) 19 (T n) (V n) ∧
      SaturatedTripledRanks (S n) (leastPositive (S n)) 19 (T n) (V n))
    (hex : bound < P cutoff) : windowMass P a t + windowMass P a u ≤ 179 / 500 * a := by
  apply profile_cap_of_tripled_core (by decide : 0 < 19) (by decide) hP hmin ha haU hbudget hT hV hzT hzV hQ hex
  intro C b hcard hzero hmiss _ hb htails _
  apply Row20.Deep19.profile_le_of_core hP ha haU hcard hzero hmiss hb
  intro k hk r hr
  simpa only [Row20.Deep19.height, Rat.cast_mul, Rat.cast_natCast, ← order19_height_eq hk] using htails k hk r hr

end Erdos361.Row2
