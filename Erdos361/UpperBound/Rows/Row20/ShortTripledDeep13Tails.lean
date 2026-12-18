module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledDeep13Caps
public import Erdos361.UpperBound.Rows.Row20.ShortTripledProfile
public import Erdos361.UpperBound.Rows.Row20.ShortTripledPrime

import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Rows.Row2.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Normalized order-thirteen tails from a trimmed violating pair -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row20.Deep13

open Shared A15 Erdos361.Certificates.T6TripledWidths

/-- At the `4/11` ramp rate, each of the first three order-thirteen tail
powers can use the shortened height. -/
theorem repeated_tail13 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} (Q : ActualShortTripledPair U S P a t u 13) (hP : StandingProfile U S P a)
    (hmin : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) (ha : shortStart ≤ a)
    (hbudget : 3 * (t + u) ≤ 1 + a) {k : ℕ} (hk : 0 < k)
    {r : ZMod 13} (hr : r ∈ sumFinset (fun _ : Fin k => Q.leftLabels + Q.rightLabels)) :
    ProfileTail U S (1 : ZMod 13) r ((k : ℝ) * tailHeight) := by
  have hslots : Q.leftLabels.card + Q.rightLabels.card = 5 := by
    rcases Q.ranks with h8 | ⟨h11, -, -⟩ | ⟨-, hcore, hslots⟩
    · norm_num at h8
    · norm_num at h11
    · omega
  have hslots' : (Q.leftLabels.card : ℝ) + Q.rightLabels.card = 5 := by exact_mod_cast hslots
  have hsmall : (Q.leftLabels.card : ℝ) + Q.rightLabels.card - 1 ≤ (4 / 11 : ℝ) * (13 : ℕ) := by
    rw [hslots']
    norm_num
  have ha₀ : 0 < a := (by norm_num [shortStart] : 0 < shortStart).trans_le ha
  have hx := Row2.minimumPeriod hP hmin ha₀
  have hQ : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 13 ∣ leastPositive (S n) ∧
      (rowResidues (S n) (leastPositive (S n)) (Q.smaller n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 13) = Q.leftLabels ∧
      (rowResidues (S n) (leastPositive (S n)) (Q.larger n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 13) = Q.rightLabels := by
    filter_upwards [hmin, Q.labels] with n hminₙ hlabels
    exact ⟨hminₙ, hlabels.1, hlabels.2.2⟩
  have hbase := (repeated_core_profile_tails Q.order_pos hx hP.le_atTop Q.smaller_limit Q.larger_limit
    Q.left_mass Q.right_mass hQ hsmall Q.excess hk hr).2
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hrun := hbase (by rw [hslots']; norm_num; linarith only [hk'])
  apply hrun.transport _ (fun _ h => h)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
  rw [hslots']
  norm_num [tailHeight]
  norm_num [shortStart] at ha
  linarith only [ha, hbudget]

/-- A four-label core for a fixed nonzero target supplies the normalized
certificate and all of its complementary tails. -/
theorem normalize_order13_tails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {C : Finset (ZMod 13)} {b : ZMod 13} (hcard : C.card = 4) (hzero : 0 ∈ C)
    (hmiss : b ∉ C + C + C) (hbEvent : ∀ᶠ n : ℕ in U, (n : ZMod 13) = b)
    (hraw : ∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => C),
      ProfileTail U S (1 : ZMod 13) r ((k : ℝ) * tailHeight)) :
    ∃ (l : List ℕ) (v : ℕ), ⟨13, 1, l⟩ ∈ knownKeys ∧ 0 ∈ coreSet l ∧ IsUnit (v : ZMod 13) ∧
      (∀ᶠ n : ℕ in U, (v : ZMod 13) * (n : ZMod 13) = 1) ∧
      ∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => coreSet l),
        ProfileTail U S (v : ZMod 13) r ((k : ℝ) * tailHeight) := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  simpa only [cast_certifiedHeights] using TripledPrime.normalize_tails level13_covered hcard hzero hmiss
    hbEvent (H := certifiedHeights) (fun k hk r hr => by simpa only [cast_certifiedHeights] using hraw k hk r hr)

/-- A violating actual order-thirteen pair supplies a checked normalized core
and every complementary tail needed by the width certificate. -/
theorem normalized_order13_tails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} (Q : ActualShortTripledPair U S P a t u 13) (hP : StandingProfile U S P a)
    (hmin : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) (ha : shortStart ≤ a)
    (hbudget : 3 * (t + u) ≤ 1 + a) :
    ∃ (l : List ℕ) (v : ℕ), ⟨13, 1, l⟩ ∈ knownKeys ∧ 0 ∈ coreSet l ∧ IsUnit (v : ZMod 13) ∧
      (∀ᶠ n : ℕ in U, (v : ZMod 13) * (n : ZMod 13) = 1) ∧
      ∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => coreSet l),
        ProfileTail U S (v : ZMod 13) r ((k : ℝ) * tailHeight) := by
  let C := Q.leftLabels + Q.rightLabels
  have hcard : C.card = 4 := by
    rcases Q.ranks with h8 | ⟨h11, -, -⟩ | ⟨-, hcore, -⟩
    · norm_num at h8
    · norm_num at h11
    · exact hcore
  have hzero : (0 : ZMod 13) ∈ C := Finset.mem_add.mpr ⟨0, Q.left_zero, 0, Q.right_zero, zero_add _⟩
  exact normalize_order13_tails hcard hzero Q.omits (Q.labels.mono fun _ h => h.2.1)
    (fun k hk r hr => repeated_tail13 Q hP hmin ha hbudget hk hr)

end Erdos361.Row20.Deep13
