module

public import Erdos361.Exact.TenSideSmallData
import Erdos361.Exact.TenSideSmallSpecial
import Erdos361.Exact.TenSideSmallTail
import Erdos361.UpperBound.Anchors.A15.DoubledProfile
import Mathlib.Tactic.Linarith

/-! # Doubled pairs at equality on the order-thirteen ramp -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared A15

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- A violation for any actual period produces contracted tails
from height at most one half minus the minimum. -/
theorem ten_side_doubled_period (D : TenSideSmallData U S P a s)
    (ha : 133 / 5720 ≤ a) {y : ℕ → ℕ} {Y : ℝ}
    (hy : IsActualPeriod U S y Y) (hY : a ≤ Y) : WindowPairCap P Y := by
  intro t u ht hu hbudget
  by_contra! hviol
  have h420 := D.hD.mono fun _ hn => (by decide : 420 ∣ 4620).trans hn
  obtain ⟨e, L, b, θ, he, -, hL₀, hL, hmiss, hc, hθ, hraw⟩ :=
    exists_contracted_doubled_tails_of_excess D.hP hy h420 ht hu hbudget hviol
  have hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b := hraw.mono fun _ hn => hn.2.1
  have htail (r : ZMod e) (hr : r ∈ L) : ProfileTail U S (1 : ZMod e) r (1 / 2 - a) := by
    intro ε hε
    filter_upwards [hraw, hθ.eventually (gt_mem_nhds hε),
      D.hP.le_atTop (eventually_gt_atTop 0)] with n hn hθn hn₀
    intro z hz hzH
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
    have herr := (div_lt_iff₀ hnR).mp hθn
    have hstart : t + u - 3 * Y / 2 ≤ 1 / 2 - a := by linarith only [hbudget, hY]
    rw [one_mul] at hz
    exact hn.2.2 z (hz.symm ▸ hr)
      (by linarith only [hzH, herr, mul_le_mul_of_nonneg_right hstart hnR.le])
  by_cases hspecial : e ∈ ([9, 13, 17, 19] : List ℕ)
  · rcases le_total s (7 / 23) with hs | hs
    · exact ten_side_small_special D ha hs hspecial L b hL₀ hL hmiss hc hb htail
    · exact ten_side_small_right D ha hs hspecial L b hL₀ hL hmiss hc hb htail
  have hd : ¬ e ∣ 4620 := by
    intro hdv
    obtain ⟨n, hn, hnb⟩ := (D.hD.and hb).exists
    apply hmiss
    exact Finset.mem_add.mpr ⟨0, hL₀, 0, hL₀,
      by rw [add_zero, ← hnb, (ZMod.natCast_eq_zero_iff n e).mpr (hdv.trans hn)]⟩
  exact ten_side_small_rank D ha he hd hspecial L b hL₀ hL hmiss hc hb htail

/-- Specialize the doubled-pair bound to the least period. -/
theorem ten_side_doubled (D : TenSideSmallData U S P a s)
    (ha : 133 / 5720 ≤ a) : WindowPairCap P a :=
  ten_side_doubled_period D ha (leastPositive_actualPeriod D.hP (by linarith)) le_rfl

end Erdos361.Reciprocal
