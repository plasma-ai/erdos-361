module

public import Erdos361.UpperBound.Rows.Row5.Assembly
import Erdos361.UpperBound.Rows.Row5.PairCap
import Erdos361.UpperBound.Rows.Row5.SmallWindows
import Erdos361.UpperBound.Rows.Row23.Small
import Erdos361.UpperBound.Rows.Row24.Basic
import Erdos361.UpperBound.Rows.T3.Truncate
import Erdos361.UpperBound.Rows.T7.TriplePrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 23 and the A4 terminal

On multiples of 4620, Row 5 supplies the terminal bound. On multiples of 420 prime to 11,
A4 supplies it from `3/70` upward. The shallow ranges use the moving cutoff. -/

@[expose] public section

open Filter

namespace Erdos361.Row23

/-- The bound at `59/140` gives the whole Row 23 ramp by monotonicity and the site bound. -/
theorem profile_le_of_terminal {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {s : ℝ} (hP : IsProfile l S P) (h : P (59 / 140) ≤ 1 / 10)
    (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168) : P s ≤ (5 * s - 1) / 11 := by
  exact (T7.profile_le_of_le hP h s).trans (max_le (by linarith) (by linarith))

/-- The cap-free A4 ranges give Row 23 on every profile of least scale at least `7/60`. -/
theorem profile_le_high {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 7 / 60 ≤ a)
    (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168) : P s ≤ (5 * s - 1) / 11 :=
  profile_le_of_terminal hP.toIsProfile (Row5.profile_le_high hP h420 ha) hs₀ hs₁

/-- A closed shallow range on multiples of 420 prime to 11. -/
def ShallowBound (lo hi : ℝ) : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ ¬ 11 ∣ n) →
    0 < a → lo ≤ a → a ≤ hi → 21 / 50 ≤ s → s ≤ 71 / 168 → P s ≤ (5 * s - 1) / 11

/-- The two shallow bounds on targets prime to 11. -/
structure ShallowBounds : Prop where
  claimFive : ShallowBound (1 / 400) (427 / 50000)
  claimSeven : ShallowBound (17 / 2000) (3 / 70)

/-- Row 23 along positive-scale profiles, given the Row 5 and A4 inputs and the shallow
ranges. -/
theorem profile_le_of_bounds
    (hcap420 : Row5.FullCap 420 (3 / 70)) (hcap4620 : Row5.FullCap 4620 (1 / 24))
    (hmid : Row5.MiddleBounds) (hsmall : Row5.SmallBound) (hshallow : ShallowBounds)
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a)
    (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168) : P s ≤ (5 * s - 1) / 11 := by
  rcases le_total (3 / 70) a with hlarge | hlarge
  · exact profile_le_of_terminal hP.toIsProfile (Row5.profile_le_A4 hcap420 hmid hP h420 hlarge) hs₀ hs₁
  rcases Row24.eventually_class h420 with h4620 | h11
  · exact profile_le_of_terminal hP.toIsProfile
      (Row5.profile_le_of_bounds hcap420 hcap4620 hmid hsmall hP h4620 ha) hs₀ hs₁
  have hclass := h420.and h11
  rcases le_total a (1 / 400) with h₁ | h₁
  · exact profile_le_small hP h420 ha h₁ hs₀ hs₁
  rcases le_total a (427 / 50000) with h₂ | h₂
  · exact hshallow.claimFive hP hclass ha h₁ h₂ hs₀ hs₁
  · exact hshallow.claimSeven hP hclass ha (by linarith) hlarge hs₀ hs₁

/-- The moving-cutoff row, given the profile inputs. -/
theorem holds_of_bounds
    (hcap420 : Row5.FullCap 420 (3 / 70)) (hcap4620 : Row5.FullCap 4620 (1 / 24))
    (hmid : Row5.MiddleBounds) (hsmall : Row5.SmallBound) (hshallow : ShallowBounds) :
    (⟨420, 21 / 50, 71 / 168, 5 / 11, -1 / 11⟩ : MiddleRow).Holds := by
  intro s hs₀ hs₁
  norm_num at hs₀ hs₁ ⊢
  have h : ScaledPrefixBound 420 s ((5 * s - 1) / 11) 0 s :=
    T3.scaledPrefixBound_of_pos (by linarith) fun _ _ _ _ hP hS ha _ hbad =>
      hbad.not_ge (profile_le_of_bounds hcap420 hcap4620 hmid hsmall hshallow hP
        (hS.mono fun _ hn => hn.1) ha hs₀ hs₁)
  have h' := h.middleThreshold le_rfl le_rfl (by linarith) (by linarith) (by linarith)
  convert h' using 1
  ring

/-- The shared pair caps leave the window and shallow-range inputs. -/
theorem holds_of_window_and_shallow_bounds
    (hmid : Row5.MiddleBounds) (hsmall : Row5.SmallBound) (hshallow : ShallowBounds) :
    (⟨420, 21 / 50, 71 / 168, 5 / 11, -1 / 11⟩ : MiddleRow).Holds :=
  holds_of_bounds Row5.fullCap420 Row5.fullCap4620 hmid hsmall hshallow

/-- The small-scale window proof leaves the shared signed-phase cells and the shallow ramp. -/
theorem holds_of_middle_and_shallow_bounds (hmid : Row5.MiddleBounds) (hshallow : ShallowBounds) :
    (⟨420, 21 / 50, 71 / 168, 5 / 11, -1 / 11⟩ : MiddleRow).Holds :=
  holds_of_window_and_shallow_bounds hmid Row5.smallBound hshallow

end Erdos361.Row23
