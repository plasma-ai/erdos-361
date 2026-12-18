module

public import Erdos361.UpperBound.General.Labels
import Erdos361.Exact.ThirteenJoinEight
import Erdos361.Exact.ThirteenJoinWidths
import Erdos361.Exact.ThirteenJoinZeroPair
import all Erdos361.UpperBound.Rows.Row26.TripledGate
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The zero minimum at eleven thirty-sixths

Order eight has a uniform gap. At the other orders the repeated
core supplies the tails for the small-scale comparison, forcing
the zero class modulo thirteen to have full density.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared A15 Row26

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}

private theorem exclude_eight (Q : ThirteenZeroPair U S 8) (hP : StandingProfile U S P 0)
    (hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) (hm : P (11 / 36) = 1 / 18) :
    False := by
  obtain ⟨u, hu, ⟨R⟩⟩ := ZeroRampPair.orderEight Q hP (by norm_num) (by norm_num)
  linarith only [hm, thirteen_join_eight_actual R hP hS (by norm_num) hu]

theorem thirteen_join_zero (hP : StandingProfile U S P 0)
    (hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) (hm : P (11 / 36) = 1 / 18) :
    ∃ μ lam : ZMod 13 → ℝ, LabelProfile U S (11 / 36) 13 μ lam ∧ μ 0 = 11 / 36 := by
  obtain ⟨e, ⟨Q⟩⟩ := thirteen_zero_pair hP hS hm
  rcases Q.ranks with rfl | ⟨he, hcard, hslots⟩
  · exact (exclude_eight Q hP hS hm).elim
  obtain ⟨n, hn, hlabels⟩ := (hS.and Q.labels).exists
  have hzero : (0 : ZMod e) ∈ Q.X + Q.Y :=
    Finset.mem_add.mpr ⟨0, Q.left_zero, 0, Q.right_zero, zero_add _⟩
  obtain ⟨key, hkey, w, hord, hw, htarget, himage⟩ :=
    core_listed he hcard hzero Q.omits Q.aperiodic hn.1 hlabels.2.1
  refine (thirteen_join_widths_small key hkey e w hord he hw hP le_rfl (by norm_num) hm ?_ ?_).2
  · filter_upwards [Q.labels] with n hn
    rw [hn.2.1, htarget]
  · intro k hk _ r hr
    rw [himage] at hr
    obtain ⟨r', hr', rfl⟩ := mem_sumFinset_image_mul hr
    have ht := ThirteenZeroPair.tail Q hP (hS.mono fun _ h => h.2) he (by omega) hk hr'
    intro ε hε
    filter_upwards [ht ε hε] with n hn z hz hzH
    exact hn z (by rw [one_mul]; exact hw.mul_left_cancel hz) hzH

end Erdos361.Reciprocal
