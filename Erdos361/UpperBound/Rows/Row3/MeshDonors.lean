module

public import Erdos361.UpperBound.Rows.Row3.MeshGrowth
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.Row3.Mesh
import Erdos361.UpperBound.Rows.Row3.StepDoubled
import Erdos361.UpperBound.Rows.Row3.TripledWindow
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Physical donor rows for the Row 3 gap

A dilated donor that fits in one period has at most the mass of the window
through its top. The paired bounds may then use that window. The tripled
bound at the least period pays the site rate for the part above the anchor.
-/

@[expose] public section

open Filter

namespace Erdos361.Row3

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The doubled pairing of a physical donor with a window at any actual period. -/
theorem mesh_donor_doubled {y : ℕ → ℕ} {Y bot top v : ℝ} {h : ℕ}
    (hP : StandingProfile U S P a) (ha : 11 / 500 ≤ a) (hy : IsActualPeriod U S y Y)
    (hY : 11 / 500 ≤ Y) (hclass : ∀ᶠ n in U, 60060 ∣ n) (hex : 3 / 55 < P (67 / 220))
    (hh : 1 ≤ h) (hb : 0 ≤ bot) (hbt : bot ≤ top) (hv : 0 ≤ v)
    (hwidth : (h : ℝ) * (top - bot) ≤ Y) (hbudget : 2 * ((h : ℝ) * top + v) ≤ 1 + Y) :
    (h : ℝ) * (P top - P bot) + windowMass P Y v ≤ Y / 2 := by
  have hdonor := mesh_donor_window hP.toIsProfile hy hh hb hbt hwidth
  have hpair := step_doubled_pair hP ha hy hY hclass hex
    (mul_nonneg (Nat.cast_nonneg h) (hb.trans hbt)) hv hbudget
  linarith only [hdonor, hpair]

/-- The least-period tripled window bound with a charge for either cutoff above the anchor. -/
theorem mesh_tripled_clipped {t u : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 < a) (hscale : a ≤ 19 / 440) (hex : 3 / 55 < P (67 / 220))
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hbudget : 3 * (t + u) ≤ 1 + a) :
    windowMass P a t + windowMass P a u ≤
      (24 / 67) * a + max 0 (t - 67 / 220) + max 0 (u - 67 / 220) := by
  let c : ℝ := 67 / 220
  have hc : 0 ≤ c := by norm_num [c]
  have hy := Row2.minimumPeriod hP (hclass.mono fun _ hn => hn.2) ha
  have hlip := (windowMassBounds U S P _ a hP.toIsProfile hy).2.1
  have hcut (z : ℝ) : windowMass P a z ≤
      windowMass P a (min z c) + max 0 (z - c) :=
    mesh_trim hlip (A := z) (C := c) le_rfl
  have htrim : 3 * (min t c + min u c) ≤ 1 + a :=
    (mul_le_mul_of_nonneg_left (add_le_add (min_le_left t c) (min_le_left u c)) (by norm_num)).trans hbudget
  have hpair := tripled_window hP hclass ha hscale hex (le_min ht hc) (le_min hu hc)
    (min_le_right t c) (min_le_right u c) htrim
  change windowMass P a t + windowMass P a u ≤
    (24 / 67) * a + max 0 (t - c) + max 0 (u - c)
  linarith only [hpair, hcut t, hcut u]

/-- The tripled pairing of a physical donor with a window at the least period. -/
theorem mesh_donor_tripled {bot top v : ℝ} {h : ℕ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 < a) (hscale : a ≤ 19 / 440) (hex : 3 / 55 < P (67 / 220))
    (hh : 1 ≤ h) (hb : 0 ≤ bot) (hbt : bot ≤ top) (hv : 0 ≤ v)
    (hwidth : (h : ℝ) * (top - bot) ≤ a) (hbudget : 3 * ((h : ℝ) * top + v) ≤ 1 + a) :
    (h : ℝ) * (P top - P bot) + windowMass P a v ≤
      (24 / 67) * a + max 0 ((h : ℝ) * top - 67 / 220) + max 0 (v - 67 / 220) := by
  have hy := Row2.minimumPeriod hP (hclass.mono fun _ hn => hn.2) ha
  have hdonor := mesh_donor_window hP.toIsProfile hy hh hb hbt hwidth
  have hpair := mesh_tripled_clipped hP hclass ha hscale hex
    (mul_nonneg (Nat.cast_nonneg h) (hb.trans hbt)) hv hbudget
  linarith only [hdonor, hpair]

end Erdos361.Row3
