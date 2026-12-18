module

public import Erdos361.UpperBound.General.Labels
import Erdos361.Exact.FourthProfileElevenCover
import Erdos361.Exact.FourthProfileElevenRefined
import Erdos361.Exact.FourthProfileElevenSix
import Erdos361.Exact.FourthProfileElevenSmall
import Erdos361.Exact.FourthProfileElevenStrict

/-!
# Equality on the order-eleven ramp below a quarter

The strict comparisons exclude every minimum scale from 23/625
up to but excluding one tenth. In the remaining range equality
forces the zero class modulo eleven to be full.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The cutoff endpoints are included. At the lower endpoint the
hypothesis on the minimum excludes a competing band construction. -/
theorem fourth_profile_eleven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 ≤ a) (hu : a < 1 / 10) (hl : 2 / 9 ≤ s) (hr : s ≤ 19 / 80)
    (hm : (3 * s - 3 / 10) / 11 ≤ P s) :
    P s = (3 * s - 3 / 10) / 11 ∧
      ∃ μ lam : ZMod 11 → ℝ, LabelProfile U S s 11 μ lam ∧ μ 0 = s := by
  refine ⟨le_antisymm (fourth_eleven_bound hP hS hl hr) hm, ?_⟩
  rcases le_or_gt a (23 / 625) with h | h
  · exact fourth_eleven_small hP hS ha h hl hr hm
  exact (hm.not_gt (fourth_profile_eleven_cover hP hl hr h.le hu
    (fourth_eleven_ledger hP hS) (fourth_eleven_strict hP hS)
    (fun hs hb => fourth_eleven_refined hP hS h.le hb hs hr)
    (fun hb hs => fourth_eleven_six hP hS hl hs hb hu))).elim

end Erdos361.Reciprocal
