module

public import Erdos361.Exact.SevenJoinSmall
import Erdos361.Exact.FifthsStability
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row15.Main
import Erdos361.UpperBound.Rows.Row16.Main
import Erdos361.UpperBound.Rows.T7.AdjacentPeriods
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-! # Small minima on the plateau above one quarter

Translation by a period between one sixtieth and one thirtieth
compares the two affine bounds on either side of the plateau.
Equality forces a full zero class on the earlier ramp.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

theorem early_plateau_small {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 1 / 4 < s) (hu : s ≤ 31 / 120) (hm : P s = 1 / 20) (ha : a ≤ 1 / 30) :
    s = 31 / 120 ∧ ∃ μ lam : ZMod 7 → ℝ, LabelProfile U S s 7 μ lam ∧ μ 0 = s := by
  have ha₀ : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have hx := hd.mono fun _ hn => hn.2
  obtain ⟨y, t, hy, ht, ht'⟩ :
      ∃ (y : ℕ → ℕ) (t : ℝ), IsActualPeriod U S y t ∧ 1 / 60 ≤ t ∧ t ≤ 1 / 30 := by
    rcases lt_or_ge a (1 / 60) with h | h
    · obtain ⟨_, z, _, Z, _, hz, h₁, h₂, h₃, h₄⟩ :=
        T7.exists_adjacentPeriods hP hx ha₀ le_rfl h
      exact ⟨z, Z, hz, by linarith, by linarith⟩
    · exact ⟨_, a, leastPositive_actualPeriod hP (by linarith), h, ha⟩
  have hstep := (Shared.windowMassBounds U S P y t hP.toIsProfile hy).1
    (show s ≤ s + t by linarith)
  rw [windowMass, windowMass, add_sub_cancel_right] at hstep
  have hlo : 1 / 5 < s - t := by linarith
  have hhi : s - t ≤ 37 / 150 := by linarith
  have hleft := (Row15.scaled_all hlo.le hhi).profile_le hP hd ha₀ (by linarith)
  have hright := (Row16.scaled_all (s := s + t) (by linarith) (by linarith)).profile_le
    hP hd ha₀ (by linarith)
  refine ⟨by linarith, ?_⟩
  obtain ⟨_, hfill⟩ := seven_join_ramp_small hP hd hlo hhi (by linarith) (by linarith)
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := s - t) (by linarith) 7
  exact (full_zero_label_at hP hx ha₀ (by linarith) hL (hfill μ lam hL) (by linarith)).2

end Erdos361.Reciprocal
