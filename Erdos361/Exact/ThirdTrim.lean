module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Rows.T3.Shell
import Erdos361.UpperBound.Shared.DonorShell
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-!
# Trimming a competitive prefix near one third

After subtracting the least positive member, two members of the full
terminal interval exclude the first part of the trim. Reflect the rest
using a member near the lower end of the terminal interval.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The removed interval costs at most half its width after subtracting
the width of the full terminal interval. -/
theorem third_trim {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile U S P a)
    (hc : 13 / 40 < c) (hch : c ≤ 1 / 3) (htail : P c - P (19 / 60) = c - 19 / 60)
    (hm : c - 1 / 4 ≤ P c) (ha : 1 / 20 ≤ a) (ha' : a ≤ 1 / 10) :
    11 / 120 - a / 2 ≤ P (1 - a - 2 * c) := by
  let b := 1 - a - 2 * c
  have hb : 0 < b := by unfold b; linarith
  have hx := leastPositive_actualPeriod hP (by linarith : 0 < a)
  have hfloor (t : ℝ) (ht : 0 ≤ t) :
      Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) U (𝓝 t) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le ht))
  have hgap := (Shared.shellGap U S P a _ _ _ _ hP
    (hfloor (19 / 60) (by norm_num)) (hfloor c (by linarith)) (by linarith)).2
  -- Any positive mass here supplies an interior scale in the reflected gap.
  have hflat (u : ℝ) (hu : b ≤ u) (hu' : u ≤ b + (c - 19 / 60)) : P u ≤ P b := by
    by_contra! h
    let v := b + (P u - P b) / 2
    have hv : b < v := by unfold v; linarith
    have hvu : v ≤ u := by
      unfold v
      linarith [Shared.profile_sub_le hP.toIsProfile hu]
    have hp : P v < P u := by
      have := Shared.profile_sub_le hP.toIsProfile hv.le
      unfold v at *
      linarith
    obtain ⟨z, Z, hvz, hzu, hz, hZ⟩ := T3.exists_member_of_lt hP (hb.trans hv).le hvu hp
    have hsum : Tendsto (fun n => ((leastPositive (S n) + z n : ℕ) : ℝ) / n) U
        (𝓝 (a + Z)) := by
      simpa only [Nat.cast_add, add_div] using hP.scale.add hZ
    refine hgap (fun n => leastPositive (S n) + z n) (a + Z)
      ((hx.mem.and hz).mono fun n hn => (S n).add_mem hn.1 hn.2) hsum ?_
    unfold b at hv hu'
    constructor <;> linarith
  -- Choose a reflecting member as close as needed to the lower endpoint.
  by_contra! h
  let δ := min (11 / 120 - a / 2 - P b) (c - 19 / 60)
  have hδ : 0 < δ := lt_min (sub_pos.mpr h) (by linarith)
  have hδ₁ : δ ≤ 11 / 120 - a / 2 - P b := min_le_left _ _
  have hδ₂ : 19 / 60 + δ ≤ c := by linarith [show δ ≤ c - 19 / 60 from min_le_right _ _]
  have hp : P (19 / 60) < P (19 / 60 + δ) := by
    linarith [Shared.profile_sub_le hP.toIsProfile hδ₂]
  obtain ⟨y, Y, hY₁, hY₂, hy, hY⟩ :=
    T3.exists_member_of_lt hP (by norm_num) (by linarith) hp
  have hsum : Tendsto (fun n => ((leastPositive (S n) + y n : ℕ) : ℝ) / n) U
      (𝓝 (a + Y)) := by
    simpa only [Nat.cast_add, add_div] using hP.scale.add hY
  have hleft : b ≤ 1 - a - Y - c := by unfold b; linarith
  have hright : 1 - a - Y - c ≤ b + (c - 19 / 60) := by unfold b; linarith
  have href := T3.profile_sub_le_of_reflect_mem (y := fun n => leastPositive (S n) + y n)
    (β := c) hP ((hx.mem.and hy).mono fun n hn => (S n).add_mem hn.1 hn.2)
    hsum (hb.trans_le hleft) (by linarith) (by linarith)
  linarith [hflat _ hleft hright]

end Erdos361.Reciprocal
