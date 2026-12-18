module

public import Erdos361.Certificates.Row6PairCap.Classes
public import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row6.Short
import Erdos361.UpperBound.Rows.T7.AdjacentPeriods
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Erdos361.Exact.FinalSmallCells
import Erdos361.Exact.FinalSmallPrefix
import Erdos361.Exact.FinalSmallShort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Excess windows at the final switch

Equality forces a pair of windows of total mass greater than half a period.
The short scales use an actual period in [1/200, 1/100], even at zero minimum.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The short cells force a pair above the cap at height 37/84. -/
theorem final_short_excess (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hm : P (37 / 84) = 3 / 28) (ha : a ≤ 1 / 200) :
    ∃ (y : ℕ → ℕ) (Y u v : ℝ), IsActualPeriod U S y Y ∧ Y < 1 ∧ 0 ≤ u ∧ 0 ≤ v ∧
      u + v ≤ min ((1 + Y) / 2) (37 / 84 + 3 * Y / 2) ∧
      Y / 2 < windowMass P Y u + windowMass P Y v := by
  by_contra hcap
  have hx := T7.eventually_pos_leastPositive hP.toIsProfile (show 0 < P (37 / 84) by linarith)
  have ha₀ : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  obtain ⟨y, Y, hy, hY₀, hY₁⟩ :
      ∃ (y : ℕ → ℕ) (Y : ℝ), IsActualPeriod U S y Y ∧ 1 / 200 ≤ Y ∧ Y ≤ 1 / 100 := by
    rcases ha.eq_or_lt with h | h
    · exact ⟨_, a, leastPositive_actualPeriod hP (by linarith), h.ge, by linarith⟩
    obtain ⟨_, y, _, Y, _, hy, h₁, h₂, h₃, h₄⟩ := T7.exists_adjacentPeriods hP hx ha₀ le_rfl h
    exact ⟨y, Y, hy, by linarith, by linarith⟩
  apply hm.ge.not_gt
  refine Certificates.Row6Short.profile_lt_of_shortRows hY₀ hY₁
    ⟨fun t => Shared.profile_nonneg hP.toIsProfile t,
      fun t ht => Shared.profile_of_nonpos hP.toIsProfile ht,
      fun t ht => final_small_prefix hP hclass hm ht, fun t => ?_,
      fun p u v hp hp₁ hu hv huv => ?_⟩
  · rcases le_total t 0 with ht | ht
    · rw [Shared.profile_of_nonpos hP.toIsProfile ht]
      exact le_max_left _ _
    · exact (Shared.profile_le_self hP.toIsProfile ht).trans (le_max_right _ _)
  · exact le_of_not_gt fun hw =>
      hcap ⟨_, _, _, _, Row6.isActualPeriod_mul hy hp, hp₁, hu, hv, huv, hw⟩

/-- The small cells force a pair above the cap for at least one admissible class. -/
theorem final_small_excess (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hm : P (37 / 84) = 3 / 28)
    (ha : 1 / 200 ≤ a) (ha' : a ≤ 1 / 24) :
    ∃ (l C : Certificates.NQ) (y : ℕ → ℕ) (Y u v : ℝ),
      (l, C) ∈ Certificates.Row6PairCap.smallClasses ∧ (l.val : ℝ) ≤ a ∧
      IsActualPeriod U S y Y ∧ Y < 1 ∧ 0 ≤ u ∧ 0 ≤ v ∧
      u + v ≤ min ((1 + Y) / 2) (C.val + 3 * Y / 2) ∧
      Y / 2 < windowMass P Y u + windowMass P Y v := by
  by_contra hcap
  have hx := leastPositive_actualPeriod hP (by linarith)
  have hper (p : ℕ) (hp : 1 ≤ p) :
      IsActualPeriod U S (fun n => p * leastPositive (S n)) (p * a) :=
    Row6.isActualPeriod_mul hx hp
  apply hm.ge.not_gt
  refine Certificates.Row6Small.profile_lt_of_smallRows ha ha'
    ⟨fun t ht => Shared.profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale t ht,
      Shared.profile_monotone hP.toIsProfile, fun t t' h => Shared.profile_sub_le hP.toIsProfile h,
      fun t ht => final_small_prefix hP hclass hm ht, fun p t hp ht h2 => ?_,
      fun p t t' hp h => (Shared.windowMassBounds U S P _ _ hP.toIsProfile (hper p hp)).1 h, ?_⟩
  · have h := Shared.twoSlots U S P a _ _ hP (hper p hp) t t ht ht (by linarith)
    simp only [windowMass] at h
    linarith
  · rintro ⟨l, C⟩ hlC hla p u v hp hp₁ hu hv huv
    exact le_of_not_gt fun hw => hcap ⟨l, C, _, _, u, v, hlC, hla, hper p hp,
      hp₁, hu, hv, huv, hw⟩

end Erdos361.Reciprocal
