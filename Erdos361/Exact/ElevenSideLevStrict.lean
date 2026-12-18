module

public import Erdos361.UpperBound.Rows.T5b.Lev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict translated Lev scores on the order-eleven ramp -/

@[expose] public section

open Filter

namespace Erdos361.Certificates.LevBranches

/-- Check the same region against a ramp lower by one hundred-millionth. -/
def Box.strictBox (B : Box) : Box :=
  { B with intercept := B.intercept.sub (SQ.ofNQ (NQ.ofFrac 1 100000000)) }

end Erdos361.Certificates.LevBranches

namespace Erdos361.T5b

open Certificates Certificates.LevBranches

/-- The strengthened checks exclude equality in the original comparison. -/
theorem levScoreStrict {B : Box} (hx : B.strictBox.extraOK = true)
    (hs : ∀ d ∈ List.range' 1 15, B.strictBox.stepOK d = true)
    (hmax : 1 ≤ ((B.hmax : ℝ) + 1) * B.a0.val)
    (hdrop : B.dropEight = false) {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, B.divisor ∣ n)
    (hs0 : (B.s0.val : ℝ) ≤ s) (hs1 : s ≤ B.s1.val) (ha0 : (B.a0.val : ℝ) ≤ a)
    (ha1 : a ≤ B.a1.val) (hclip : ∀ r ∈ B.clip, ∀ b p : ℝ, r.Holds ![s, b, a, p])
    (ht : 0 ≤ B.top s a) (h2a : B.stepped = false → 2 * a < B.top s a) :
    (B.rate.val : ℝ) * a + P (B.top s a) < B.slope.val * s + B.intercept.val := by
  refine lt_of_le_of_lt (levScore hx hs hmax hdrop hP hD hs0 hs1 ha0 ha1 hclip ht h2a) ?_
  change B.slope.val * s + (B.intercept.sub (SQ.ofNQ (NQ.ofFrac 1 100000000))).val < _
  rw [SQ.val_sub, SQ.val_ofNQ, NQ.val_ofFrac]
  norm_num
  linarith

end Erdos361.T5b
