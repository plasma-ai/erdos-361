module

public import Erdos361.Exact.TwoBandTerminal
import Erdos361.Exact.TwoBandMidFixedEight
import Erdos361.Exact.TwoBandMidFixedRows
import Erdos361.Exact.TwoBandMidJointCosts
import Erdos361.Exact.TwoBandSmallFixed
import Erdos361.Exact.TwoBandSmallSparse
import Mathlib.Tactic.Linarith

/-! # The fixed cover at 921/3080 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- On multiples of 4620, every fixed cell gives strictly less mass than the plateau. -/
theorem two_band_mid_fixed {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : TwoBandTerminal U S P a (921 / 3080))
    (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hp : WindowPairCapUpTo P a (921 / 3080))
    (hl : 27 / 1000 < a) (hu : a ≤ 1223 / 29260) : False :=
  two_band_mid_fixed_rows D hclass hp hl.le hu
    (two_band_small_fixed D (by linarith only [hl]) hu)
    (two_band_small_sparse D (by linarith only [hl]) hu)
    (fun _ ht hb => two_band_mid_fixed_eight D.hP hclass D.hm.ge hl.le hu ht hb)
    two_band_mid_fixed_cost

end Erdos361.Reciprocal
