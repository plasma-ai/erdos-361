module

public import Erdos361.UpperBound.Rows.Row20.Basic
import all Erdos361.UpperBound.Rows.Row2.PureEight
import all Erdos361.UpperBound.Rows.Row2.PureEightResidual
import Erdos361.Certificates.A15Powers.FixedEight13
import Erdos361.Certificates.A15Powers.FixedEight27
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The eighth-power bound at equality on multiples of 4620

All three exceptional quotients have scores strictly below the benchmark.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared A15 Row20 Certificates Certificates.A15Powers

theorem two_band_mid_fixed_eight {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hm : benchmark ≤ P anchor) (hal : 27 / 1000 ≤ a) (har : a ≤ 1223 / 29260)
    (ht : 0 ≤ t) (hb : 8 * t ≤ 1 + a) : windowMass P a t ≤ a / 7 := by
  by_contra! hviol
  have ha : 0 < a := by linarith only [hal]
  obtain ⟨e, T, he, hT, hz, hact⟩ := Row2.exists_fixedEight_of_excess hP hS ha ht hb hviol
  let x := fun n => leastPositive (S n)
  change 3 / 56 ≤ P Row2.cutoff at hm
  apply not_lt_of_ge hm
  rcases he with rfl | rfl | rfl
  · have hrank : ∀ᶠ n in U, ((rowResidues (S n) (x n) (T n)).image
        (ZMod.cast : ZMod (x n) → ZMod 13)).card = 2 := hact.mono fun _ hn => by
      obtain ⟨-, -, -, -, -, h⟩ := hn
      rcases h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · omega
      · omega
    have h := Row2.fixed_eight_profile (p := 1) (rank := 2) (by decide : 0 < 13)
      (by decide) (by decide) hP hS hal har hb hviol hT hz hact hrank
      (by norm_num [NQ.val_ofFrac]) (by
        intro b hb₀ hb₁ _ xs hlen hxs hbound hmiss w hw
        exact fixedEight13_score hb₀ hb₁ (by omega) hxs hbound hmiss hw)
    exact lt_of_le_of_lt h (by norm_num [fixedEightGate, NQ.val_ofFrac])
  · have hx₀ := hS.mono fun _ hn => hn.2
    have hx := Row2.minimumPeriod hP hx₀ ha
    have h := orderNineteen_pureEight_profile hP hx hx₀ hT hz
      (hact.mono fun _ hn => Row2.fixedEight_orderNineteen hn)
      (by linarith only [hal]) har hb hviol
    exact lt_of_le_of_lt h (by norm_num)
  · have hrank : ∀ᶠ n in U, ((rowResidues (S n) (x n) (T n)).image
        (ZMod.cast : ZMod (x n) → ZMod 27)).card = 4 := hact.mono fun _ hn => by
      obtain ⟨-, -, -, -, -, h⟩ := hn
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
      · omega
      · omega
      · exact h
    have h := Row2.fixed_eight_profile (p := 3) (rank := 4) (by decide : 0 < 27)
      (by decide) (by decide) hP hS hal har hb hviol hT hz hact hrank
      (by norm_num [NQ.val_ofFrac]) (by
        intro b hb₀ hb₁ hb₃ xs hlen hxs hbound hmiss w hw
        exact fixedEight27_score hb₀ hb₁ hb₃ (by omega) hxs hbound hmiss hw)
    exact lt_of_le_of_lt h (by norm_num [fixedEightGate, NQ.val_ofFrac])

end Erdos361.Reciprocal
