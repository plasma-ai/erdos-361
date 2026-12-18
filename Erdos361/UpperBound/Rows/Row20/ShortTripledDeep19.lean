module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledPrime
public import Erdos361.UpperBound.Rows.Row20.ShortTripledProfile

import Erdos361.Certificates.T6TripledWidths.Coverage19
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Rows.Row2.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The physical tripled comparison at order nineteen -/

@[expose] public section

open Filter
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row20.Deep19

open Shared A15 TripledPrime Erdos361.Certificates.T6TripledWidths

/-- The original one-copy order-nineteen height bounds the shorter ramp tail. -/
def oneCopyHeight : ℚ := 1013647867201398 / 3221583750000000

/-- The common certified heights for the repeated order-nineteen core. -/
def height (k : ℕ) : ℚ := (k : ℚ) * oneCopyHeight

/-- The existing width tables apply at the common order-nineteen heights. -/
theorem width_checks : WidthChecks 19 height := by
  constructor <;> decide +kernel

private theorem ranks {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t u : ℝ}
    (Q : ActualShortTripledPair U S P a t u 19) :
    (Q.leftLabels + Q.rightLabels).card = 6 ∧ Q.leftLabels.card + Q.rightLabels.card = 7 := by
  rcases Q.ranks with h8 | ⟨h11, -, -⟩ | ⟨-, hcore, hslots⟩
  · norm_num at h8
  · norm_num at h11
  · exact ⟨hcore, hslots.trans (congrArg (· + 1) hcore)⟩

/-- At the ramp rate, actual order-nineteen pairs have complete tails at the
checked shortened height. -/
theorem repeated_tail19 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} (Q : ActualShortTripledPair U S P a t u 19) (hP : StandingProfile U S P a)
    (hmin : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) (ha : shortStart ≤ a)
    (hbudget : 3 * (t + u) ≤ 1 + a) {k : ℕ} (hk : 0 < k)
    {r : ZMod 19} (hr : r ∈ sumFinset (fun _ : Fin k => Q.leftLabels + Q.rightLabels)) :
    ProfileTail U S (1 : ZMod 19) r (height k : ℝ) := by
  have hslots : (Q.leftLabels.card : ℝ) + Q.rightLabels.card = 7 := by exact_mod_cast (ranks Q).2
  have hsmall : (Q.leftLabels.card : ℝ) + Q.rightLabels.card - 1 ≤ (4 / 11 : ℝ) * (19 : ℕ) := by
    rw [hslots]
    norm_num
  have ha₀ : 0 < a := (by norm_num [shortStart] : 0 < shortStart).trans_le ha
  have hx := Row2.minimumPeriod hP hmin ha₀
  have hQ : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 19 ∣ leastPositive (S n) ∧
      (rowResidues (S n) (leastPositive (S n)) (Q.smaller n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 19) = Q.leftLabels ∧
      (rowResidues (S n) (leastPositive (S n)) (Q.larger n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 19) = Q.rightLabels :=
    (hmin.and Q.labels).mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩
  have hbase := (repeated_core_profile_tails Q.order_pos hx hP.le_atTop Q.smaller_limit Q.larger_limit
    Q.left_mass Q.right_mass hQ hsmall Q.excess hk hr).2
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hrun := hbase (by rw [hslots]; norm_num; linarith only [hk'])
  apply hrun.transport _ (fun _ h => h)
  rw [height, Rat.cast_mul, Rat.cast_natCast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
  rw [hslots]
  norm_num [oneCopyHeight]
  norm_num [shortStart] at ha
  linarith only [ha, hbudget]

/-- The raw order-nineteen core and its complete tails imply the anchor cap. -/
theorem profile_le_of_core {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {C : Finset (ZMod 19)} {b : ZMod 19} (hP : StandingProfile U S P a)
    (ha : shortStart ≤ a) (haU : a ≤ highStart) (hcard : C.card = 6) (hzero : 0 ∈ C)
    (hmiss : b ∉ C + C + C) (hbEvent : ∀ᶠ n : ℕ in U, (n : ZMod 19) = b)
    (hraw : ∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => C),
      ProfileTail U S (1 : ZMod 19) r (height k : ℝ)) : P anchor ≤ benchmark := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  obtain ⟨l, v, hkey, hC₀, hv, hb, hTail⟩ := normalize_tails level19_covered hcard hzero hmiss hbEvent hraw
  have hH₀ (k : ℕ) : 0 ≤ (height k : ℝ) := by
    rw [height, Rat.cast_mul, Rat.cast_natCast]
    exact mul_nonneg (Nat.cast_nonneg _) (by norm_num [oneCopyHeight])
  exact profile_le_of_normalized_core hP ha haU width_checks (fun k _ => hH₀ k)
    (by norm_num [height, oneCopyHeight, anchor]) (by norm_num [height, oneCopyHeight, anchor])
    (by norm_num [height, oneCopyHeight, anchor]) hkey (by decide) hC₀ hv hb hTail

/-- The actual order-nineteen branch of the all-420 ramp tripled gate. -/
theorem profile_le_of_order19 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} (Q : ActualShortTripledPair U S P a t u 19) (hP : StandingProfile U S P a)
    (hmin : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) (ha : shortStart ≤ a) (haU : a ≤ highStart)
    (hbudget : 3 * (t + u) ≤ 1 + a) : P anchor ≤ benchmark :=
  profile_le_of_core hP ha haU (ranks Q).1
    (Finset.mem_add.mpr ⟨0, Q.left_zero, 0, Q.right_zero, zero_add _⟩)
    Q.omits (Q.labels.mono fun _ h => h.2.1) (fun _ hk _ hr => repeated_tail19 Q hP hmin ha hbudget hk hr)

end Erdos361.Row20.Deep19
