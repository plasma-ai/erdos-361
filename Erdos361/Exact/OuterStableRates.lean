module

public import Erdos361.Exact.OuterStableRatesCore
import Erdos361.Exact.OuterRowApprox

/-! # Limiting lower bounds for a competitive prefix in either column -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

theorem outer_stable_rates {U : Ultrafilter ℕ} {N x : ℕ → ℕ} {k : ℕ} {s m : ℝ}
    (hk : 6 ≤ k) (hl : 1 / ((k : ℝ) + 1) < s) (hu : s < 1 / (k : ℝ))
    (hU : (U : Filter ℕ) ≤ atTop)
    (hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 s))
    (hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 m))
    (hc : ∀ᶠ n in U, OuterTarget k n ∧ OuterCompetitive k s (N n) n (x n)) :
    OuterStableRates U k s m :=
  outer_stable_rates_of_rows hk hl hU (hc.mono fun _ h => h.1)
    (fun _ hr => outer_row_limit hk hl hu hU hN hx hc hr)

end Erdos361.Reciprocal
