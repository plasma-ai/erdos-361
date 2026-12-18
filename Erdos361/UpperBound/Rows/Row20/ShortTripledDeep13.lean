module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledDeep13Tails

import Mathlib.Tactic.NormNum

/-! # Physical width rows from the normalized order-thirteen tails -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row20.Deep13

open Shared A15 T6 Erdos361.Certificates.T6TripledWidths

/-- The physical score bound supplied by a checked normalized order-thirteen core. -/
theorem profile_le_of_normalized_core {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {v : ℕ} {l : List ℕ} (hP : StandingProfile U S P a) (ha : shortStart ≤ a) (haU : a ≤ highStart)
    (hkey : ⟨13, 1, l⟩ ∈ knownKeys) (hC₀ : 0 ∈ coreSet l) (hv : IsUnit (v : ZMod 13))
    (hb : ∀ᶠ n : ℕ in U, (v : ZMod 13) * (n : ZMod 13) = 1)
    (hTail : ∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => coreSet l),
      ProfileTail U S (v : ZMod 13) r ((k : ℝ) * tailHeight)) : P anchor ≤ benchmark := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hH₀ (k : ℕ) : 0 ≤ (certifiedHeights k : ℝ) := by
    rw [cast_certifiedHeights]
    exact mul_nonneg (Nat.cast_nonneg _) (by norm_num [tailHeight])
  exact TripledPrime.profile_le_of_normalized_core hP ha haU width_checks (fun k _ => hH₀ k)
    (by norm_num [cast_certifiedHeights, tailHeight, anchor])
    (by norm_num [cast_certifiedHeights, tailHeight, anchor])
    (by norm_num [cast_certifiedHeights, tailHeight, anchor]) hkey (by decide) hC₀ hv hb
    (fun k hk r hr => by simpa only [cast_certifiedHeights] using hTail k hk r hr)

/-- The actual order-thirteen branch of the all-420 ramp tripled gate. -/
theorem profile_le_of_order13 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} (Q : ActualShortTripledPair U S P a t u 13) (hP : StandingProfile U S P a)
    (hmin : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) (ha : shortStart ≤ a) (haU : a ≤ highStart)
    (hbudget : 3 * (t + u) ≤ 1 + a) : P anchor ≤ benchmark := by
  obtain ⟨l, v, hkey, hC₀, hv, hb, hTail⟩ := normalized_order13_tails Q hP hmin ha hbudget
  exact profile_le_of_normalized_core hP ha haU hkey hC₀ hv hb hTail

end Erdos361.Row20.Deep13
