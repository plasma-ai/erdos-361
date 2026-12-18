module

public import Erdos361.Exact.SevenRightCostCheckDefs
import Mathlib.Tactic.IntervalCases

/-! # Excluding orders eight through twenty at thirteen thirty-sixths -/

@[expose] public section

namespace Erdos361.Reciprocal.SevenRight

open Certificates.Row17Dense.Kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
/-- The cost budget leaves fifteen triples of order, target and support
size. The repeat and pair tests reject every support in those levels. -/
theorem check_all {d b k : ℕ} (hd₀ : 8 ≤ d) (hd₁ : d ≤ 20) (hndvd : ¬ d ∣ 60)
    (hb₀ : 0 < b) (hb₁ : b < d) (hbdiv : b ∣ d) (hgcd : d.gcd 60 ∣ b)
    (hlo : 3 * d ≤ 13 * (k + 1)) (hhi : 13 * (k + 1) ≤ 3 * d + 18) :
    (level d b k).all (reject d b) = true := by
  have hk : k ≤ 5 := by omega
  interval_cases d <;> interval_cases b <;>
    first
    | exact (hndvd (by decide)).elim
    | exact False.elim ((by decide : ¬ _ ∣ _) hbdiv)
    | exact False.elim ((by decide : ¬ _ ∣ _) hgcd)
    | interval_cases k
  all_goals first | omega | as_aux_lemma => decide +kernel

end Erdos361.Reciprocal.SevenRight
