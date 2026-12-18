module

public import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.Exact.HalfTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The paired window bound near one half

Excess mass forces a saturated quotient of fixed order. Its zero class
contains every multiple above a height strictly below half the target.
A member of the dense top interval in the target class supplies the
complementary term.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

/-- A full top interval excludes every saturated quotient at positive scale. -/
theorem half_pair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a c : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 6 ∣ n ∧ 0 < leastPositive (S n)) (hc : 17 / 36 < c)
    (hch : c ≤ 1 / 2) (htail : P c - P (17 / 36) = c - 17 / 36)
    (ha : 0 < a) : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ c → 2 * (u + v) ≤ 1 + a →
      windowMass P a u + windowMass P a v ≤ a / 2 := by
  intro u v hu huv _ hbudget
  by_contra! hbad
  let δ := windowMass P a u + windowMass P a v - a / 2
  have hδ : 0 < δ := sub_pos.mpr hbad
  have heq : windowMass P a u + windowMass P a v = a / 2 + δ := by dsimp [δ]; ring
  have heven : ∀ᶠ n : ℕ in U, Even n :=
    hS.mono fun _ hn => even_iff_two_dvd.mpr ((by decide : 2 ∣ 6).trans hn.1)
  obtain ⟨d, b, A, B, T, V, θ, _, hd, _, _, _, hzero, hsub, _, _, _, _, _, hθ, hsat⟩ :=
    saturatedWindowPair_profile hP heven (leastPositive_actualPeriod hP ha) hu huv hbudget heq hδ
  have hAB : (0 : ZMod d) ∈ A + B := by
    simpa only [add_zero] using Finset.add_mem_add hzero (hsub hzero)
  have hsmall := hθ.eventually (gt_mem_nhds ha)
  have hpos : ∀ᶠ n in (U : Filter ℕ), 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hhit := half_tail hP hc htail d hd
  obtain ⟨n, hn, hno, ht, ⟨_, _, hfill⟩, y, hy, _, hyc, hym⟩ :=
    (hpos.and (hP.omits.and (hsmall.and (hsat.and hhit)))).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have htop := mul_le_mul_of_nonneg_right hch hn'.le
  have hyn : y ≤ n := by exact_mod_cast (show (y : ℝ) ≤ n by linarith)
  have hrest : n - y ∈ S n := by
    apply hfill
    · rwa [Nat.cast_sub hyn, hym, sub_self]
    · rw [Nat.cast_sub hyn]
      linarith [(div_lt_iff₀ hn').mp ht, mul_le_mul_of_nonneg_right hbudget hn'.le]
  exact hno (by simpa only [Nat.add_sub_of_le hyn] using (S n).add_mem hy hrest)

end Erdos361.Reciprocal
