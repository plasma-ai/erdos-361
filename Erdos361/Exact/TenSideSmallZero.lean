module

public import Erdos361.Exact.TenSideSmallData
import Erdos361.Exact.TenSideSmallEight
import Erdos361.Exact.TenSideSmallWidths
import Erdos361.Exact.ThirteenJoinZeroPair
import all Erdos361.UpperBound.Rows.Row26.TripledGate
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The zero minimum on the order-thirteen ramp

The rate `35/97` gives a strict excess throughout the ramp, including
its left endpoint. At zero scale the unshortened tails suffice for
the comparison across all listed orders.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared A15 Row26

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}

theorem ten_side_zero {s : ℝ} (D : TenSideSmallData U S P 0 s) :
    ∃ μ lam : ZMod 13 → ℝ, LabelProfile U S s 13 μ lam ∧ μ 0 = s := by
  have hs : 0 ≤ s := by linarith only [D.hl]
  obtain ⟨e, ⟨Q⟩⟩ := zero_ramp_pair (rate := 35 / 97) D.hP D.hS hs D.hu.le le_rfl
    (by linarith only [D.hl, D.hm])
  rcases Q.ranks with rfl | ⟨he, hcard, hslots⟩
  · obtain ⟨u, hu, ⟨R⟩⟩ := Q.orderEight D.hP hs le_rfl
    exact (ten_side_small_eight_actual D R (by norm_num) hu).elim
  obtain ⟨n, hn, hlabels⟩ := (D.hS.and Q.labels).exists
  have hzero : (0 : ZMod e) ∈ Q.X + Q.Y :=
    Finset.mem_add.mpr ⟨0, Q.left_zero, 0, Q.right_zero, zero_add _⟩
  obtain ⟨key, hkey, w, hord, hw, htarget, himage⟩ :=
    core_listed he hcard hzero Q.omits Q.aperiodic hn.1 hlabels.2.1
  refine (ten_side_widths_small key hkey e w hord he hw D (by linarith only [D.hu]) ?_ ?_).2
  · filter_upwards [Q.labels] with n hn
    rw [hn.2.1, htarget]
  · intro k hk _ r hr
    rw [himage] at hr
    obtain ⟨r', hr', rfl⟩ := mem_sumFinset_image_mul hr
    have ht := Q.tail D.hP (D.hS.mono fun _ h => h.2) hs D.hu.le le_rfl he (by omega) hk hr'
    intro ε hε
    filter_upwards [ht ε hε] with n hn z hz hzH
    exact hn z (by rw [one_mul]; exact hw.mul_left_cancel hz) hzH

end Erdos361.Reciprocal
