module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith

/-! # Anchor A5: the entry bound

Anchor A5 is `P(37/84) ≤ 3/28` on multiples of 420 for least scales `a ≥ 17/133`. Both proofs
start from the pure triple at the actual period `2 x_n` and the cutoff `t = (1 + 2a)/3`. When
`t - 2a ≤ a` it bounds the whole prefix through `t`, and the site bound closes the range
`[1/7, 9/56]`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.A5

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Twice the least positive member is an actual period of scale `2 a`. -/
theorem doubleLeast_actualPeriod (hP : StandingProfile U S P a) (ha : 0 < a) :
    IsActualPeriod U S (fun n => 2 * leastPositive (S n)) (2 * a) := by
  have hx := leastPositive_actualPeriod hP ha
  refine ⟨hx.mem.mono fun n hn => ?_, ?_, by linarith⟩
  · simpa only [two_mul] using (S n).add_mem hn hn
  · simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul hP.scale

/-- **Entry.** The pure triple at period `2 x_n` and cutoff `t = (1 + 2a)/3`:
`P(t) - P(t - 2a) ≤ 2a/3` for `1/9 ≤ a ≤ 1/4`. -/
theorem entry (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha₁ : 1 / 9 ≤ a)
    (ha₂ : a ≤ 1 / 4) : P ((1 + 2 * a) / 3) - P ((1 - 4 * a) / 3) ≤ 2 * a / 3 := by
  have htriple := pureTriple U S P a _ (2 * a) ((1 + 2 * a) / 3) hP h420
    (doubleLeast_actualPeriod hP (by linarith)) (by linarith) (by linarith) (by linarith)
  rwa [windowMass, show (1 + 2 * a) / 3 - 2 * a = (1 - 4 * a) / 3 by ring] at htriple

/-- **The empty donor.** On `1/7 ≤ a ≤ 9/56` the donor cutoff `(1 - 4a)/3` is at most `a`,
so the entry bound holds for the whole prefix through `t ≤ 37/84`. -/
theorem profile_le_of_emptyDonor (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₁ : 1 / 7 ≤ a) (ha₂ : a ≤ 9 / 56) : P (37 / 84) ≤ 3 / 28 := by
  have hentry := entry hP h420 (by linarith) (by linarith)
  rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale ((1 - 4 * a) / 3) (by linarith)]
    at hentry
  have hsite := profile_sub_le hP.toIsProfile (show (1 + 2 * a) / 3 ≤ 37 / 84 by linarith)
  linarith

end Erdos361.A5
