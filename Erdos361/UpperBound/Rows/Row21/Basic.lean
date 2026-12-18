module

public import Erdos361.UpperBound.General.Windows
public import Erdos361.UpperBound.Rows.T5b.High
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Row 21: the benchmark, the high scales and the assembly

Row 21 is `⟨420, 3/10, 43/140, 4/11, -3/55⟩`: on multiples of 420 the prefix through `s` has
density at most `R(s) = (4s - 3/5)/11` for `3/10 ≤ s ≤ 43/140`.
-/

@[expose] public section

open Filter

namespace Erdos361.Row21

/-- The benchmark `R(s) = (4s - 3/5)/11`. -/
noncomputable def bound (s : ℝ) : ℝ := (4 * s - 3 / 5) / 11

/-- **The moving doubled gate** from the scale `A`: on multiples of 420 with
`A ≤ a ≤ 327/5000`, an excess `R(s) < P(s)` at a cutoff of `[3/10, 7/23]` caps every two
windows through `u, v ≤ 7/23` with `2(u + v) ≤ 1 + a` by `a/2`. -/
def DoubledGate (A : ℝ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
    A ≤ a → a ≤ 327 / 5000 → 3 / 10 ≤ s → s ≤ 7 / 23 → bound s < P s →
    WindowPairCapUpTo P a (7 / 23)

/-- The doubled gate from a scale holds from every larger scale. -/
theorem DoubledGate.mono {A B : ℝ} (h : DoubledGate A) (hAB : A ≤ B) : DoubledGate B :=
  fun U S P a s hP hclass hB => h U S P a s hP hclass (hAB.trans hB)

/-- **High scales**: above `327/5000`, A1 gives the row at every
cutoff; `J(s) = max(3/55, s - 1/4)` meets `R(s)` at `3/10` and at `43/140`. -/
theorem high {s : ℝ} (hl : 3 / 10 ≤ s) (hr : s ≤ 43 / 140) (aHi : ℝ) :
    ScaledPrefixBound 420 s (bound s) (327 / 5000) aHi :=
  T5b.high dvd_rfl (by unfold bound; linarith) (by unfold bound; linarith)

/-- **Assembly.** Row 21 follows from its bound at every scale of every cutoff. -/
theorem holds_of_scaled
    (h : ∀ s : ℝ, 3 / 10 ≤ s → s ≤ 43 / 140 → ScaledPrefixBound 420 s (bound s) 0 s) :
    (⟨420, 3/10, 43/140, 4/11, -3/55⟩ : MiddleRow).Holds := by
  refine T5b.holds_of_scaled (by norm_num) (by norm_num) (fun s hs _ => ?_) fun s hs hs' => ?_
  · norm_num at hs ⊢
    linarith
  · norm_num at hs hs'
    convert h s hs hs' using 1
    unfold bound
    push_cast
    ring

end Erdos361.Row21
