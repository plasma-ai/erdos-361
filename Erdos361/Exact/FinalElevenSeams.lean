module

public import Erdos361.Exact.FinalElevenPhase
import Erdos361.Certificates.Row24Phase.BandG6
import Erdos361.Certificates.Row24Phase.BandG7
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exclusion of the G7 and G6 seams at equality

Check the strict integer comparisons one cell at a time, then use the
verified covers of both closed bands.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.Row24Phase

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

set_option maxHeartbeats 100000000 in
private theorem strictG7 : bandG7.all (fun cp => cp.2.all (strictPiece cp.1)) = true := by
  simp only [bandG7, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

/-- Equality is impossible in the closed gap between seven and six windows. -/
theorem final_eleven_G7 (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₀ : (20 * s - 4) / 77 ≤ a)
    (ha₁ : a ≤ (24 * s - 7) / 55) (heq : P s = (5 * s - 1) / 11)
    (hcap : WindowPairCap P a) : False :=
  final_eleven_band hP h420 (by norm_num; linarith) (by norm_num; linarith)
    (by linarith) heq hcap bandG7_ok strictG7 coverG7_ok
    (by norm_num [Line.val, loG7]; linarith) (by norm_num [Line.val, hiG7]; linarith)

set_option maxHeartbeats 100000000 in
private theorem strictG6 : bandG6.all (fun cp => cp.2.all (strictPiece cp.1)) = true := by
  simp only [bandG6, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

/-- Equality is impossible on the closed six-window seam through `2/25`. -/
theorem final_eleven_G6 (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₀ : (10 * s - 2) / 33 ≤ a)
    (ha₁ : a ≤ 2 / 25) (heq : P s = (5 * s - 1) / 11)
    (hcap : WindowPairCap P a) : False :=
  final_eleven_band hP h420 (by norm_num; linarith) (by norm_num; linarith)
    (by linarith) heq hcap bandG6_ok strictG6 coverG6_ok
    (by norm_num [Line.val, loG6]; linarith) (by norm_num [Line.val, hiG6]; linarith)

end Erdos361.Reciprocal
