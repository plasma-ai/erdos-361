module

public import Erdos361.UpperBound.General.Windows
import Erdos361.Certificates.Row24Phase.BandB1
import Erdos361.Certificates.Row24Phase.BandB2
import Erdos361.UpperBound.Rows.Row24.PhaseCover
import Erdos361.Exact.FinalElevenPhase
import Erdos361.Exact.FinalElevenZoneWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Excluding equality below the packing region

The five window bounds leave Bx, B1 and B2. The strict corner costs
exclude equality on these closed bands, including both sides of Bx.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.Row24Phase

set_option maxHeartbeats 15000000 in
private theorem strictBx : bandBx.all (fun cp => cp.2.all (strictPiece cp.1)) = true := by
  simp only [bandBx, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 15000000 in
private theorem strictB1 : bandB1.all (fun cp => cp.2.all (strictPiece cp.1)) = true := by
  simp only [bandB1, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 15000000 in
private theorem strictB2 : bandB2.all (fun cp => cp.2.all (strictPiece cp.1)) = true := by
  simp only [bandB2, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

/-- The order-eleven bound cannot be attained between 2/25 and the packing region. -/
theorem final_eleven_zone {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s < 4 / 9) (ha₀ : 2 / 25 ≤ a)
    (ha₁ : a < (18 - 24 * s) / 77) (heq : P s = (5 * s - 1) / 11)
    (hcap : WindowPairCap P a) : False := by
  have hs : s ≤ 1 := by linarith
  rcases final_eleven_zone_bands hP hs₀ hs₁ ha₀ ha₁ heq hcap with
    ⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rcases le_or_gt s (109 / 248) with h | h
    · exact final_eleven_band hP h420 (by norm_num; linarith) (by norm_num; linarith)
        hs heq hcap bandBx_ok strictBx coverBxLeft_ok
        (by norm_num [Line.val, loBxLeft]; linarith) (by norm_num [Line.val, hiBxLeft]; linarith)
    · exact final_eleven_band hP h420 (by norm_num; linarith) (by norm_num; linarith)
        hs heq hcap bandBx_ok strictBx coverBxRight_ok
        (by norm_num [Line.val, loBxRight]; linarith) (by norm_num [Line.val, hiBxRight]; linarith)
  · exact final_eleven_band hP h420 (by norm_num; linarith) (by norm_num; linarith)
      hs heq hcap bandB1_ok strictB1 coverB1_ok
      (by norm_num [Line.val, loB1]; linarith) (by norm_num [Line.val, hiB1]; linarith)
  · exact final_eleven_band hP h420 (by norm_num; linarith) (by norm_num; linarith)
      hs heq hcap bandB2_ok strictB2 coverB2_ok
      (by norm_num [Line.val, loB2]; linarith) (by norm_num [Line.val, hiB2]; linarith)

end Erdos361.Reciprocal
