module

public import Erdos361.UpperBound.Rows.T5b.High
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Row 26: the benchmark, the high scales and the assembly

Row 26 is `⟨4620, 133/440, 11/36, 4/13, -1/26⟩`: on multiples of 4620 the prefix through `s`
has density at most `R13(s) = (4s - 1/2)/13` for `133/440 ≤ s ≤ 11/36`.
-/

@[expose] public section

namespace Erdos361.Row26

/-- The benchmark `R13(s) = (4s - 1/2)/13`. -/
noncomputable def bound (s : ℝ) : ℝ := (4 * s - 1 / 2) / 13

/-- **High scales**: above `327/5000`, A1 gives the row at every cutoff;
`J(s) = max(3/55, s - 1/4)` meets `R13(s)` at `133/440` and at `11/36`. -/
theorem high {s : ℝ} (hl : 133 / 440 ≤ s) (hr : s ≤ 11 / 36) (aHi : ℝ) :
    ScaledPrefixBound 4620 s (bound s) (327 / 5000) aHi :=
  T5b.high (by norm_num) (by unfold bound; linarith) (by unfold bound; linarith)

/-- **Assembly.** Row 26 follows from its bound at every scale of every cutoff. -/
theorem holds_of_scaled
    (h : ∀ s : ℝ, 133 / 440 ≤ s → s ≤ 11 / 36 → ScaledPrefixBound 4620 s (bound s) 0 s) :
    (⟨4620, 133/440, 11/36, 4/13, -1/26⟩ : MiddleRow).Holds := by
  refine T5b.holds_of_scaled (by norm_num) (by norm_num) (fun s hs _ => ?_) fun s hs hs' => ?_
  · norm_num at hs ⊢
    linarith
  · norm_num at hs hs'
    convert h s hs hs' using 1
    unfold bound
    push_cast
    ring

end Erdos361.Row26
