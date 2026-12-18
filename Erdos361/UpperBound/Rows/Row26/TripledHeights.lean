module

public import Erdos361.UpperBound.Rows.Row26.TripledPair
public import Erdos361.UpperBound.Anchors.A15.TripledWidths
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Anchors.A15.TripledTailLimits
import Erdos361.UpperBound.Rows.Row2.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Row 26: tail heights of the core of a violating tripled pair

Outside order eight, each cross pair of occupied input fibers has
combined occupancy above `f = 48e/133 - ⌊(e + 1)/3⌋ + 1`, with `1 < f < 2`. Every label of
`k • C` then has a full physical tail from the pair sum `k T`, and from the shortened sum
`k (T - f a)` when `k (2f - 2) ≥ 1` (`A15.repeated_core_profile_tails`). With
`A_s = (1 - 3s)/5` and a pair sum `T ≤ (1 + a)/3`, also `T ≤ s + 2a` below `A_s`, the shortened
height is at most `k (s + (2 - f) A_s)` at every scale: below `A_s` from `T ≤ s + 2a`, above it
from `T ≤ (1 + a)/3`, the two bounds meeting at `A_s`. The unshortened height is at most
`k (1 + c)/3` for any `c ≥ a`.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row26

open Shared A15

/-- The lower bound `f = 48e/133 - ⌊(e + 1)/3⌋ + 1` on the combined occupancy of an occupied
cross pair of a saturated core of order `e`, in units of one fiber. -/
def fiberRate (e : ℕ) : ℚ := 48 * (e : ℚ) / 133 - ((e + 1) / 3 : ℕ) + 1

/-- At every listed order, `1 < f < 2`. -/
theorem fiberRate_bounds {e : ℕ} (he : e ∈ tripledOrders) : 1 < fiberRate e ∧ fiberRate e < 2 := by
  have h : ∀ e ∈ tripledOrders, 1 < fiberRate e ∧ fiberRate e < 2 := by decide +kernel
  exact h e he

/-- The tail height of `k • C` at the cutoff `s`: `k (s + (2 - f)(1 - 3s)/5)` when
`k (2f - 2) ≥ 1`, and `k (1 + c)/3` otherwise. -/
noncomputable def tailHeight (e k : ℕ) (s c : ℝ) : ℝ :=
  if 1 ≤ (k : ℚ) * (2 * fiberRate e - 2) then k * (s + (2 - fiberRate e) * ((1 - 3 * s) / 5))
  else k * (1 + c) / 3

/-- **Tail heights.** Outside order eight, if the pair sum of an actual pair is at most
`(1 + a)/3`, and also at most `s + 2a` when the scale is below `A_s`, and the scale is at most
`c`, every label of `k • C` has a full physical tail from `tailHeight e k s c`. -/
theorem TripledPair.tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} {e : ℕ} (Q : TripledPair U S P a t u e) (hP : StandingProfile U S P a)
    (hx₀ : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) (ha : 0 < a) (he : e ≠ 8) {s c : ℝ}
    (hsum : t + u ≤ s + 2 * a ∨ (1 - 3 * s) / 5 ≤ a) (hb : 3 * (t + u) ≤ 1 + a) (hc : a ≤ c)
    {k : ℕ} (hk : 0 < k)
    {r : ZMod e} (hr : r ∈ sumFinset (fun _ : Fin k => Q.leftLabels + Q.rightLabels)) :
    ProfileTail U S (1 : ZMod e) r (tailHeight e k s c) := by
  obtain ⟨hord, -, hslots⟩ := Q.saturated he
  obtain ⟨-, -, -, hsat⟩ := tripledOrders_spec hord
  obtain ⟨hf₁, hf₂⟩ := fiberRate_bounds hord
  have hx := Row2.minimumPeriod hP hx₀ ha
  have hQ : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ e ∣ leastPositive (S n) ∧
      (rowResidues (S n) (leastPositive (S n)) (Q.smaller n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = Q.leftLabels ∧
      (rowResidues (S n) (leastPositive (S n)) (Q.larger n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = Q.rightLabels := by
    filter_upwards [hx₀, Q.labels] with n hxₙ hlabel
    exact ⟨hxₙ, hlabel.1, hlabel.2.2⟩
  have hslots' : (Q.leftLabels.card : ℝ) + Q.rightLabels.card = (((e + 1) / 3 : ℕ) : ℝ) + 1 := by
    exact_mod_cast hslots
  have hsat' : (133 : ℝ) * (((e + 1) / 3 : ℕ) : ℝ) ≤ 48 * e := by exact_mod_cast hsat
  let f : ℝ := fiberRate e
  have hf : f = 2 - ((Q.leftLabels.card : ℝ) + Q.rightLabels.card - 48 / 133 * e) := by
    dsimp [f, fiberRate]
    push_cast
    rw [hslots']
    ring
  have hf₁' : (1 : ℝ) < f := by dsimp only [f]; exact_mod_cast hf₁
  have hf₂' : f < 2 := by dsimp only [f]; exact_mod_cast hf₂
  have hsmall : (Q.leftLabels.card : ℝ) + Q.rightLabels.card - 1 ≤ (48 / 133 : ℝ) * e := by
    rw [hslots']
    linarith only [hsat']
  obtain ⟨hrough, hshort⟩ := repeated_core_profile_tails Q.order_pos hx hP.le_atTop
    Q.smaller_limit Q.larger_limit Q.left_mass Q.right_mass hQ hsmall Q.excess hk hr
  unfold tailHeight
  split_ifs with hfit
  · have hc' : ((1 : ℚ) : ℝ) ≤ (((k : ℚ) * (2 * fiberRate e - 2) : ℚ) : ℝ) := Rat.cast_le.mpr hfit
    have hfit' : 1 ≤ (k : ℝ) * (2 * f - 2) := by simpa [f] using hc'
    have hshort' := hshort (by nlinarith only [hfit', congrArg (fun z : ℝ => (k : ℝ) * 2 * z) hf])
    apply hshort'.transport _ (fun _ h => h)
    rw [← hf]
    have hbase : t + u - f * a ≤ s + (2 - f) * ((1 - 3 * s) / 5) := by
      rcases hsum with hsum | hA
      · rcases le_total a ((1 - 3 * s) / 5) with hA | hA
        · nlinarith only [hsum, hA, hf₂']
        · nlinarith only [hb, hA, hf₁']
      · nlinarith only [hb, hA, hf₁']
    exact mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg k)
  · apply hrough.transport _ (fun _ h => h)
    have h := mul_le_mul_of_nonneg_left (show t + u ≤ (1 + c) / 3 by linarith only [hb, hc])
      (Nat.cast_nonneg (α := ℝ) k)
    linarith only [h]

end Erdos361.Row26
