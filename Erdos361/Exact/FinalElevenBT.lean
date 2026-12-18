module

public import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row24.PhaseCover
import Erdos361.Exact.FinalElevenPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict profile bound on the BT triangle -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared Certificates.Row24Phase

set_option maxHeartbeats 8000000 in
private theorem strictBT : bandBT.all (fun cp => cp.2.all (strictPiece cp.1)) = true := by
  decide +kernel

/-- The signed phase cells exclude equality between the packing range and the quarter bridge. -/
theorem final_eleven_BT {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (hcap : WindowPairCap P a) (_hs₀ : 61 / 140 ≤ s) (hs₁ : s < 4 / 9)
    (ha : 27 / 250 ≤ a) (ha' : a ≤ (24 * s - 7) / 33) :
    P s < (5 * s - 1) / 11 := by
  have h₀ : (2641 : ℝ) / 6000 ≤ s := by linarith
  have hlo : loBT.val s ≤ a := by norm_num [Line.val, loBT]; linarith
  have hhi : a ≤ hiBT.val s := by norm_num [Line.val, hiBT]; linarith
  refine lt_of_le_of_ne (band_le hP h420 hcap bandBT_ok coverBT_ok
    (by norm_num; linarith) (by norm_num; linarith) (by linarith) hlo hhi) ?_
  intro heq
  exact final_eleven_band hP h420 (by norm_num; linarith) (by norm_num; linarith)
    (by linarith) heq hcap bandBT_ok strictBT coverBT_ok hlo hhi


end Erdos361.Reciprocal
