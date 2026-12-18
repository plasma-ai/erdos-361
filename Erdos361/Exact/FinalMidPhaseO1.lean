module

public import Erdos361.UpperBound.Rows.Row6.Mid
import all Erdos361.Exact.FinalMidPhase
import Erdos361.Exact.FinalMidPhaseSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The saturated branch of O1 at equality

The same open-hole and endpoint checks apply to all twenty cells with
a saturated triple of index four.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates Row6

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem o1_strict : Row6Mid.tiling_o1d4.all Row6Mid.strictCost = true := by
  decide +kernel

/-- In O1 an equality profile has no saturated triple of index four. -/
theorem final_o1_nosat {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hm : P (37 / 84) = 3 / 28) (ha : 783 / 10000 ≤ a) (ha' : a ≤ 4 / 49) :
    NoSat P a 4 := by
  by_contra h
  apply tiling_eq hP hclass hm (by linarith) Row6Mid.tiling_o1d4_ok o1_strict
  · simpa [NQ.val, NQ.den] using ha
  · simpa [NQ.val, NQ.den] using ha'
  · exact fun _ hq => nomatch hq
  · rintro _ ⟨⟩
    exact h

end Erdos361.Reciprocal
