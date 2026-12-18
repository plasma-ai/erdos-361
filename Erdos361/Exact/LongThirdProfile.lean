module

public import Erdos361.Exact.LongThirdTransfer
import Erdos361.Exact.LongThirdConductor
import Erdos361.Exact.LongThirdData
import Erdos361.Exact.LongThirdEquality
import Erdos361.Exact.LongThirdLarge
import Erdos361.Exact.LongThirdMid
import Erdos361.Exact.LongThirdMixed
import Erdos361.Exact.LongThirdPair
import Erdos361.Exact.LongThirdSmall
import Erdos361.Exact.ZeroAffine
import Mathlib.Tactic.Linarith

/-! # Equality throughout the open plateau up to three eighths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

/-- A constant upper bound past the cutoff forces a gap. At
minimum scale zero it would also force positive mass at zero. -/
private theorem long_third_data {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 1 / 3 < s) (hu : s < 3 / 8) (ha : 0 ≤ a) (hm : P s = 1 / 12) :
    LongThirdData U S P a s := by
  have hb := le_antisymm (long_third_cap hP hS le_rfl)
    (hm.ge.trans (profile_monotone hP.toIsProfile hu.le))
  refine ⟨hP, hS, hl, hu, ?_, hm, hb⟩
  rcases ha.eq_or_lt with rfl | h
  · have h := zero_affine_left (q := 0) (r := 1 / 12) hP (hS.mono fun _ hn => hn.2) hu
      (fun _ _ hv => by linarith [long_third_cap hP hS hv]) (by linarith)
      (le_refl 0) (by linarith)
    linarith [profile_of_nonpos hP.toIsProfile (le_refl 0)]
  exact h

/-- The gap bounds pairs at every actual period. Reversing the
windows and testing the mixed triple exclude the scales up to
one eighth. Larger minima force the full interval. -/
theorem long_third_profile {s : ℝ} (hl : 1 / 3 < s) (hu : s < 3 / 8) :
    LongThirdProfile s := by
  intro U S P a hP hS ha hm
  have D := long_third_data hP hS hl hu ha hm
  rcases lt_or_ge (1 / 8) a with hh | hh
  · exact long_third_large D hh
  have hc : LongThirdCap U S P := long_third_pair D
  have hx := hc (leastPositive_actualPeriod hP D.ha)
  rcases lt_or_ge a (1 / 12) with h | h
  · exact (long_third_small D h hx (long_third_sparse D)).elim
  have ht := long_third_mixed D h hh
  rcases lt_or_ge a (1 / 9) with h' | h'
  · exact (long_third_mid D h h' hc ht).elim
  · exact (long_third_high D h' hh hx ht).elim

end Erdos361.Reciprocal
