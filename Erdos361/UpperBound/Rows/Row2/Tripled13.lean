module

public import Erdos361.UpperBound.Anchors.A15.TripledProfile
public import Erdos361.UpperBound.Rows.Row2.Basic
public import Erdos361.UpperBound.Rows.Row20.ShortTripledDeep13

import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The order-thirteen comparison at the fixed Row 2 rate -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row2

open A15 Shared

private theorem order13_height_eq {k : ℕ} (hk : 0 < k) :
    (tripledHeight 13 k : ℝ) = (k : ℝ) * Row20.Deep13.tailHeight := by
  have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have hf : tripledFiberRate 13 = (827 / 500 : ℚ) := by norm_num [tripledFiberRate]
  have hfit : (1 : ℚ) ≤ (k : ℚ) * (2 * (827 / 500) - 2) := by norm_num; linarith only [hk']
  have h : tripledHeight 13 k = (k : ℚ) * Row20.Deep13.tailHeight := by
    unfold tripledHeight
    simp only [hf, ite_eq_left hfit]
    have hbase : (1 / 3 : ℚ) + (1 / 3 - 827 / 500) * (414127999 / 32541250000) = Row20.Deep13.tailHeight := by
      norm_num [Row20.Deep13.tailHeight]
    rw [hbase, max_eq_right]
    norm_num [Row20.Deep13.tailHeight]
    linarith only [hk']
  exact_mod_cast h

/-- At the fixed Row 2 rate, the saturated order-thirteen actual quotient
also has the original checked tail heights and therefore cannot violate the pair cap. -/
theorem order13_profile_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} {T V : ℕ → ℕ} (hP : StandingProfile U S P a)
    (hmin : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (ha : shortEnd ≤ a) (haU : a ≤ highStart) (hbudget : 3 * (t + u) ≤ 1 + a)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 u))
    (hzT : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
      U (𝓝 (windowMass P a t)))
    (hzV : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (V n)).card : ℝ) / n)
      U (𝓝 (windowMass P a u)))
    (hQ : ∀ᶠ n : ℕ in U, ActualTripledQuotient (S n) n (leastPositive (S n)) 13 (T n) (V n) ∧
      SaturatedTripledRanks (S n) (leastPositive (S n)) 13 (T n) (V n))
    (hex : bound < P cutoff) : windowMass P a t + windowMass P a u ≤ 179 / 500 * a := by
  by_contra! hviol
  have ha₀ : 0 < a := (by norm_num [shortEnd] : 0 < shortEnd).trans_le ha
  have hx := minimumPeriod hP hmin ha₀
  obtain ⟨b, X, Y, hX, hY, hmiss, -, hlabels⟩ := exists_fixed_tripled_labels (hQ.mono fun _ h => h.1)
  obtain ⟨n, hn, -, -, hXn, hYn⟩ := (hQ.and hlabels).exists
  have hranks := hn.2
  dsimp only [SaturatedTripledRanks] at hranks
  rw [hXn, hYn] at hranks
  obtain ⟨hcore, hslots⟩ : (X + Y).card = 4 ∧ X.card + Y.card = (13 + 1) / 3 + 1 := by
    rcases hranks with h8 | ⟨-, -, -, -, hcard, hslot⟩
    · norm_num at h8
    · exact ⟨hcard, hslot.trans (congrArg (· + 1) hcard)⟩
  have hz : (0 : ZMod 13) ∈ X + Y := Finset.mem_add.mpr ⟨0, hX, 0, hY, zero_add _⟩
  have hfixed : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 13 ∣ leastPositive (S n) ∧
      (rowResidues (S n) (leastPositive (S n)) (T n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 13) = X ∧
      (rowResidues (S n) (leastPositive (S n)) (V n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 13) = Y :=
    (hmin.and hlabels).mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩
  have hUpper : a ≤ (1 - 3 * Row20.anchor) / 2 := haU.trans (by norm_num [highStart, Row20.anchor])
  have hraw (k : ℕ) (hk : 0 < k) (r : ZMod 13) (hr : r ∈ sumFinset (fun _ : Fin k => X + Y)) :
      ProfileTail U S (1 : ZMod 13) r ((k : ℝ) * Row20.Deep13.tailHeight) := by
    rw [← order13_height_eq hk]
    exact tripled_profile_tail_at_height (by decide : 0 < 13) (by decide : 13 ∈ deepTripledOrders)
      hx hP.le_atTop ha hUpper hbudget hT hV hzT hzV hfixed hslots hviol hk hr
  obtain ⟨l, v, hkey, hC₀, hv, hb, hTail⟩ := Row20.Deep13.normalize_order13_tails hcore hz hmiss
    (hlabels.mono fun _ h => h.2.1) hraw
  exact (not_le_of_gt hex) (Row20.Deep13.profile_le_of_normalized_core hP ha haU hkey hC₀ hv hb hTail)

end Erdos361.Row2
