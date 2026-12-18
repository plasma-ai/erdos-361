module

public import Erdos361.Exact.EighthRampData
import Erdos361.UpperBound.Rows.Row22.UnitWedgeRows
import Erdos361.UpperBound.Rows.T7.Cap420
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Strictness on the three polygons of the unit donor wedge

Each translated comparison uses the anchor excess for the pair bound.
The weighted sum of the profile inequalities lies strictly below the
ramp throughout its polygon, including the sides.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row22 Shared

set_option maxHeartbeats 8000000 in
private theorem strictWedgeCell0 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hanchor : 1 / 12 < P (23 / 60))
    (hg0 : 0 ≤ 1 + (-8) * a)
    (hg1 : 0 ≤ 27 + (-70) * s)
    (hg2 : 0 ≤ (-196) + 715 * a + 280 * s) : P s < (4 * s - 3 / 5) / 11 := by
  have ha24 : 1 / 24 ≤ a := by linarith only [hg0, hg1, hg2]
  have ha : 0 < a := by linarith only [ha24]
  have hy := leastPositive_actualPeriod hP ha
  let E : ℕ → ℝ
    | 0 => s
    | 1 => (3 / 4) + (-3) * a
    | 2 => (1 / 4) + a
    | 3 => 1 + (-2) * a + (-1) * s
    | 4 => (1 / 2) + 2 * a + (-1) * s
    | 5 => 6 * a + (-1) * s
    | 6 => (3 / 4) + (-13 / 4) * a
    | 7 => (1 / 4) + (3 / 4) * a
    | 8 => (1 / 2) + (-9 / 2) * a + s
    | 9 => (-1 / 2) * a + s
    | 10 => (3 / 4) + (-7 / 2) * a
    | 11 => (1 / 4) + (1 / 2) * a
    | 12 => (1 / 2) + (3 / 2) * a + (-1) * s
    | 13 => (11 / 2) * a + (-1) * s
    | 14 => (3 / 4) + (-15 / 4) * a
    | 15 => (1 / 4) + (1 / 4) * a
    | 16 => (1 / 2) + (-5) * a + s
    | 17 => (-1) * a + s
    | 18 => (3 / 4) + (-4) * a
    | 19 => (1 / 4)
    | 20 => 1 + (-3) * a + (-1) * s
    | 21 => (1 / 2) + a + (-1) * s
    | 22 => 5 * a + (-1) * s
    | 23 => (3 / 4) + (-17 / 4) * a
    | 24 => (1 / 4) + (-1 / 4) * a
    | 25 => (1 / 2) + (-11 / 2) * a + s
    | 26 => (-3 / 2) * a + s
    | 27 => (3 / 4) + (-9 / 2) * a
    | 28 => (1 / 4) + (-1 / 2) * a
    | 29 => (1 / 2) + (1 / 2) * a + (-1) * s
    | 30 => (9 / 2) * a + (-1) * s
    | 31 => (3 / 4) + (-19 / 4) * a
    | 32 => (1 / 4) + (-3 / 4) * a
    | 33 => (1 / 2) + (-6) * a + s
    | 34 => (-2) * a + s
    | 35 => (3 / 4) + (-5) * a
    | 36 => (1 / 4) + (-1) * a
    | _ => a
  have hr0 : (P (E 9) - P (E 26)) + (P (E 21) - P (E 37)) ≤
      a / 2 + max 0 (((-1 / 2) * a + s) + ((1 / 2) + a + (-1) * s) - (1 + a) / 2) := by
    have h := T7.cap420 U S P a _ a hP h420 hanchor ha24 hy ((-1 / 2) * a + s) ((1 / 2) + a + (-1) * s)
      (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have ht := wedge_clip_le (b := E 26) (t := E 9) (u := ((-1 / 2) * a + s)) (Y := a) hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E])
    have hu := wedge_clip_le (b := E 37) (t := E 21) (u := ((1 / 2) + a + (-1) * s)) (Y := a) hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E])
    linarith only [h, ht, hu]
  have hr1 : (P (E 26) - P (E 37)) + (P (E 4) - P (E 21)) ≤
      a / 2 + max 0 (((-3 / 2) * a + s) + ((1 / 2) + 2 * a + (-1) * s) - (1 + a) / 2) := by
    have h := T7.cap420 U S P a _ a hP h420 hanchor ha24 hy ((-3 / 2) * a + s) ((1 / 2) + 2 * a + (-1) * s)
      (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have ht := wedge_clip_le (b := E 37) (t := E 26) (u := ((-3 / 2) * a + s)) (Y := a) hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E])
    have hu := wedge_clip_le (b := E 21) (t := E 4) (u := ((1 / 2) + 2 * a + (-1) * s)) (Y := a) hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E])
    linarith only [h, ht, hu]
  have hr2 : (P (E 16) - P (E 33)) + (P (E 13) - P (E 30)) ≤
      a / 2 + max 0 (((1 / 2) + (-5) * a + s) + ((11 / 2) * a + (-1) * s) - (1 + a) / 2) := by
    have h := T7.cap420 U S P a _ a hP h420 hanchor ha24 hy ((1 / 2) + (-5) * a + s) ((11 / 2) * a + (-1) * s)
      (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have ht := wedge_clip_le (b := E 33) (t := E 16) (u := ((1 / 2) + (-5) * a + s)) (Y := a) hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E])
    have hu := wedge_clip_le (b := E 30) (t := E 13) (u := ((11 / 2) * a + (-1) * s)) (Y := a) hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E])
    linarith only [h, ht, hu]
  have hr3 : (P (E 2) - P (E 19)) + (P (E 28) - P (E 37)) ≤
      a / 2 + max 0 (((1 / 4) + a) + ((1 / 4) + (-1 / 2) * a) - (1 + a) / 2) := by
    have h := T7.cap420 U S P a _ a hP h420 hanchor ha24 hy ((1 / 4) + a) ((1 / 4) + (-1 / 2) * a)
      (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have ht := wedge_clip_le (b := E 19) (t := E 2) (u := ((1 / 4) + a)) (Y := a) hP.toIsProfile (by norm_num [E]) (by norm_num [E])
    have hu := wedge_clip_le (b := E 37) (t := E 28) (u := ((1 / 4) + (-1 / 2) * a)) (Y := a) hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E])
    linarith only [h, ht, hu]
  have hr4 : (P (E 19) - P (E 36)) + (P (E 11) - P (E 28)) ≤
      a / 2 + max 0 (((1 / 4)) + ((1 / 4) + (1 / 2) * a) - (1 + a) / 2) := by
    have h := T7.cap420 U S P a _ a hP h420 hanchor ha24 hy ((1 / 4)) ((1 / 4) + (1 / 2) * a)
      (by norm_num [E]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have ht := wedge_clip_le (b := E 36) (t := E 19) (u := ((1 / 4))) (Y := a) hP.toIsProfile (by norm_num [E]) (by norm_num [E])
    have hu := wedge_clip_le (b := E 28) (t := E 11) (u := ((1 / 4) + (1 / 2) * a)) (Y := a) hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E])
    linarith only [h, ht, hu]
  have hr5 : 2 * (P (E 32) - P (E 37)) - (P (E 10) - P (E 20)) ≤
      0 + max 0 (2 * E 32 + 0 * a - E 10) + max 0 (E 20 - (2 * E 37 + 0 * a)) := by
    have h := growthRow (h := 2) hP.toIsProfile hy (by decide) 0
      (bot := E 37) (top := E 32) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (E 20) (E 10)
    norm_num at h ⊢
    exact h
  have hr6 : 2 * (P (E 34) - P (E 37)) - (P (E 15) - P (E 20)) ≤
      0 + max 0 (2 * E 34 + 0 * a - E 15) + max 0 (E 20 - (2 * E 37 + 0 * a)) := by
    have h := growthRow (h := 2) hP.toIsProfile hy (by decide) 0
      (bot := E 37) (top := E 34) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (E 20) (E 15)
    norm_num at h ⊢
    exact h
  have hr7 : 1 * (P (E 0) - P (E 1)) + (P (E 2) - P (E 3)) ≤
      1 * E 0 + 2 * a - (1 * E 1 + 2 * a) + max 0 (1 - (1 * E 0 + 2 * a) - E 3) + max 0 (E 2 - 1 + (1 * E 1 + 2 * a)) := by
    have h := reflectRow (h := 1) hP.toIsProfile hP.omits hy (by decide) 2
      (bot := E 1) (top := E 0) (b := E 3) (t := E 2)
      (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
    norm_num at h ⊢
    exact h
  have hr8 : 1 * (P (E 0) - P (E 1)) + (P (E 36) - P (E 37)) ≤
      1 * E 0 + 4 * a - (1 * E 1 + 4 * a) + max 0 (1 - (1 * E 0 + 4 * a) - E 37) + max 0 (E 36 - 1 + (1 * E 1 + 4 * a)) := by
    have h := reflectRow (h := 1) hP.toIsProfile hP.omits hy (by decide) 4
      (bot := E 1) (top := E 0) (b := E 37) (t := E 36)
      (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
    norm_num at h ⊢
    exact h
  have hr9 : 1 * (P (E 1) - P (E 2)) + (P (E 1) - P (E 2)) ≤
      1 * E 1 + 2 * a - (1 * E 2 + 2 * a) + max 0 (1 - (1 * E 1 + 2 * a) - E 2) + max 0 (E 1 - 1 + (1 * E 2 + 2 * a)) := by
    have h := reflectRow (h := 1) hP.toIsProfile hP.omits hy (by decide) 2
      (bot := E 2) (top := E 1) (b := E 2) (t := E 1)
      (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
    norm_num at h ⊢
    exact h
  have hr10 : 1 * (P (E 3) - P (E 4)) + (P (E 33) - P (E 34)) ≤
      1 * E 3 + 4 * a - (1 * E 4 + 4 * a) + max 0 (1 - (1 * E 3 + 4 * a) - E 34) + max 0 (E 33 - 1 + (1 * E 4 + 4 * a)) := by
    have h := reflectRow (h := 1) hP.toIsProfile hP.omits hy (by decide) 4
      (bot := E 4) (top := E 3) (b := E 34) (t := E 33)
      (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
    norm_num at h ⊢
    exact h
  have hr11 : 5 * (P (E 34) - P (E 37)) + (P (E 0) - P (E 9)) ≤
      5 * E 34 + 0 * a - (5 * E 37 + 0 * a) + max 0 (1 - (5 * E 34 + 0 * a) - E 9) + max 0 (E 0 - 1 + (5 * E 37 + 0 * a)) := by
    have h := reflectRow (h := 5) hP.toIsProfile hP.omits hy (by decide) 0
      (bot := E 37) (top := E 34) (b := E 9) (t := E 0)
      (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
    norm_num at h ⊢
    exact h
  have hr12 : 2 * (P (E 3) - P (E 20)) + (3 - 2) * (P (E 0) - P (E 17)) ≤
      a + max 0 (((1 - 2 * 2) * a + 2 * a + 2 * ((1 + (-2) * a + (-1) * s) - (1 - 2 * (1 + (-2) * a + (-1) * s) - (3 - 2) * (s) + 2 * a))) / (2 + 1)) / 8 := by
    have h := wedge_repeated_le (j := 2) (u := (1 + (-2) * a + (-1) * s)) (v := (s)) (W := a)
      hP h420 hy (by decide) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
      (by linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
      (by intro _; linarith only [hg0, hg1, hg2]) (by apply min_eq_left; norm_num [E]; linarith only [hg0, hg1, hg2])
    have ht := wedge_clip_le (b := E 20) (t := E 3) (u := (1 + (-2) * a + (-1) * s)) (Y := a) hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E])
    have hv := wedge_clip_le (b := E 17) (t := E 0) (u := (s)) (Y := a) hP.toIsProfile (by norm_num [E]) (by norm_num [E])
    norm_num at h ht hv ⊢
    linarith only [h, ht, hv]
  have hr13 : 1 * (P (E 20) - P (E 37)) + (3 - 1) * (P (E 0) - P (E 17)) ≤
      a + max 0 (((1 - 2 * 1) * a + 1 * ((1 + (-3) * a + (-1) * s) - a) + 1 * ((1 + (-3) * a + (-1) * s) - (1 - 1 * (1 + (-3) * a + (-1) * s) - (3 - 1) * (s) + 2 * a))) / (1 + 1)) / 8 := by
    have h := wedge_repeated_le (j := 1) (u := (1 + (-3) * a + (-1) * s)) (v := (s)) (W := ((1 + (-3) * a + (-1) * s) - a))
      hP h420 hy (by decide) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
      (by linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
      (by intro hj; norm_num at hj) (by apply min_eq_right; norm_num [E]; linarith only [hg0, hg1, hg2])
    have ht := wedge_clip_le (b := E 37) (t := E 20) (u := (1 + (-3) * a + (-1) * s)) (Y := a) hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E])
    have hv := wedge_clip_le (b := E 17) (t := E 0) (u := (s)) (Y := a) hP.toIsProfile (by norm_num [E]) (by norm_num [E])
    norm_num at h ht hv ⊢
    linarith only [h, ht, hv]
  have ht0 : P (E 30) - P (E 31) ≤ P (E 13) - P (E 14) := by
    exact wedge_translate_le (bot := E 31) (top := E 30) (b := E 14) (t := E 13)
      hP.toIsProfile hy 1 (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
      (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
  have ht1 : P (E 31) - P (E 32) ≤ P (E 14) - P (E 15) := by
    exact wedge_translate_le (bot := E 32) (top := E 31) (b := E 15) (t := E 14)
      hP.toIsProfile hy 1 (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
      (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
  have ht2 : P (E 32) - P (E 33) ≤ P (E 15) - P (E 16) := by
    exact wedge_translate_le (bot := E 33) (top := E 32) (b := E 16) (t := E 15)
      hP.toIsProfile hy 1 (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
      (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
  have ht3 : P (E 33) - P (E 34) ≤ P (E 16) - P (E 17) := by
    exact wedge_translate_le (bot := E 34) (top := E 33) (b := E 17) (t := E 16)
      hP.toIsProfile hy 1 (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
      (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
  have hm3 : P (E 3) - P (E 10) ≤ E 3 - E 10 :=
    profile_sub_le hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2])
  have hm10 : P (E 10) - P (E 11) ≤ E 10 - E 11 :=
    profile_sub_le hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2])
  have hm11 : P (E 11) - P (E 13) ≤ E 11 - E 13 :=
    profile_sub_le hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2])
  have hm16 : P (E 17) ≤ P (E 16) :=
    profile_monotone hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2])
  have hm17 : P (E 17) - P (E 20) ≤ E 17 - E 20 :=
    profile_sub_le hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2])
  have hm20 : P (E 20) - P (E 30) ≤ E 20 - E 30 :=
    profile_sub_le hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2])
  have hm30 : P (E 30) - P (E 32) ≤ E 30 - E 32 :=
    profile_sub_le hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2])
  have hm32 : P (E 32) - P (E 33) ≤ E 32 - E 33 :=
    profile_sub_le hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2])
  have hm34 : P (E 37) ≤ P (E 34) :=
    profile_monotone hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2])
  have hbudget : (5251 / 100000) * (a / 2 + max 0 (((-1 / 2) * a + s) + ((1 / 2) + a + (-1) * s) - (1 + a) / 2)) +
      (5251 / 100000) * (a / 2 + max 0 (((-3 / 2) * a + s) + ((1 / 2) + 2 * a + (-1) * s) - (1 + a) / 2)) +
      (153539 / 500000) * (a / 2 + max 0 (((1 / 2) + (-5) * a + s) + ((11 / 2) * a + (-1) * s) - (1 + a) / 2)) +
      (58601 / 1000000) * (a / 2 + max 0 (((1 / 4) + a) + ((1 / 4) + (-1 / 2) * a) - (1 + a) / 2)) +
      (58601 / 1000000) * (a / 2 + max 0 (((1 / 4)) + ((1 / 4) + (1 / 2) * a) - (1 + a) / 2)) +
      (58601 / 1000000) * (0 + max 0 (2 * E 32 + 0 * a - E 10) + max 0 (E 20 - (2 * E 37 + 0 * a))) +
      (117203 / 1000000) * (0 + max 0 (2 * E 34 + 0 * a - E 15) + max 0 (E 20 - (2 * E 37 + 0 * a))) +
      (78387 / 200000) * (1 * E 0 + 2 * a - (1 * E 1 + 2 * a) + max 0 (1 - (1 * E 0 + 2 * a) - E 3) + max 0 (E 2 - 1 + (1 * E 1 + 2 * a))) +
      (58601 / 1000000) * (1 * E 0 + 4 * a - (1 * E 1 + 4 * a) + max 0 (1 - (1 * E 0 + 4 * a) - E 37) + max 0 (E 36 - 1 + (1 * E 1 + 4 * a))) +
      (56317 / 250000) * (1 * E 1 + 2 * a - (1 * E 2 + 2 * a) + max 0 (1 - (1 * E 1 + 2 * a) - E 2) + max 0 (E 1 - 1 + (1 * E 2 + 2 * a))) +
      (5251 / 100000) * (1 * E 3 + 4 * a - (1 * E 4 + 4 * a) + max 0 (1 - (1 * E 3 + 4 * a) - E 34) + max 0 (E 33 - 1 + (1 * E 4 + 4 * a))) +
      (5251 / 100000) * (5 * E 34 + 0 * a - (5 * E 37 + 0 * a) + max 0 (1 - (5 * E 34 + 0 * a) - E 9) + max 0 (E 0 - 1 + (5 * E 37 + 0 * a))) +
      (10607 / 62500) * (a + max 0 (((1 - 2 * 2) * a + 2 * a + 2 * ((1 + (-2) * a + (-1) * s) - (1 - 2 * (1 + (-2) * a + (-1) * s) - (3 - 2) * (s) + 2 * a))) / (2 + 1)) / 8) +
      (163621 / 1000000) * (a + max 0 (((1 - 2 * 1) * a + 1 * ((1 + (-3) * a + (-1) * s) - a) + 1 * ((1 + (-3) * a + (-1) * s) - (1 - 1 * (1 + (-3) * a + (-1) * s) - (3 - 1) * (s) + 2 * a))) / (1 + 1)) / 8) +
      (1 / 1000000) * (E 3 - E 10) +
      (29301 / 500000) * (E 10 - E 11) +
      (1 / 1000000) * (E 11 - E 13) +
      (1 / 500000) * (E 17 - E 20) +
      (1 / 1000000) * (E 20 - E 30) +
      (1 / 500000) * (E 30 - E 32) +
      (3 / 1000000) * (E 32 - E 33) < (4 * s - 3 / 5) / 11 := by
    have hb0 : ((-1 / 2) * a + s) + ((1 / 2) + a + (-1) * s) - (1 + a) / 2 ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have hb1 : ((-3 / 2) * a + s) + ((1 / 2) + 2 * a + (-1) * s) - (1 + a) / 2 ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have hb2 : ((1 / 2) + (-5) * a + s) + ((11 / 2) * a + (-1) * s) - (1 + a) / 2 ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have hb3 : ((1 / 4) + a) + ((1 / 4) + (-1 / 2) * a) - (1 + a) / 2 ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have hb4 : ((1 / 4)) + ((1 / 4) + (1 / 2) * a) - (1 + a) / 2 ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have hb5 : 2 * E 32 + 0 * a - E 10 ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have hb6 : E 20 - (2 * E 37 + 0 * a) ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have hb7 : 2 * E 34 + 0 * a - E 15 ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have hb8 : 1 - (1 * E 0 + 2 * a) - E 3 ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have hb9 : E 2 - 1 + (1 * E 1 + 2 * a) ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have hb10 : 1 - (1 * E 0 + 4 * a) - E 37 ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have hb11 : E 36 - 1 + (1 * E 1 + 4 * a) ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have hb12 : 1 - (1 * E 1 + 2 * a) - E 2 ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have hb13 : E 1 - 1 + (1 * E 2 + 2 * a) ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have hb14 : 1 - (1 * E 3 + 4 * a) - E 34 ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have hb15 : E 33 - 1 + (1 * E 4 + 4 * a) ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have hb17 : 0 ≤ E 0 - 1 + (5 * E 37 + 0 * a) := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have hb18 : 0 ≤ ((1 - 2 * 2) * a + 2 * a + 2 * ((1 + (-2) * a + (-1) * s) - (1 - 2 * (1 + (-2) * a + (-1) * s) - (3 - 2) * (s) + 2 * a))) / (2 + 1) := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    simp only [max_eq_left hb0,
      max_eq_left hb1,
      max_eq_left hb2,
      max_eq_left hb3,
      max_eq_left hb4,
      max_eq_left hb5,
      max_eq_left hb6,
      max_eq_left hb7,
      max_eq_left hb8,
      max_eq_left hb9,
      max_eq_left hb10,
      max_eq_left hb11,
      max_eq_left hb12,
      max_eq_left hb13,
      max_eq_left hb14,
      max_eq_left hb15,
      max_eq_right hb17,
      max_eq_right hb18]
    rcases le_or_gt 0 (1 - (5 * E 34 + 0 * a) - E 9) with hb16 | hb16
    · simp only [max_eq_right hb16]
      rcases le_or_gt 0 (((1 - 2 * 1) * a + 1 * ((1 + (-3) * a + (-1) * s) - a) + 1 * ((1 + (-3) * a + (-1) * s) - (1 - 1 * (1 + (-3) * a + (-1) * s) - (3 - 1) * (s) + 2 * a))) / (1 + 1)) with hb19 | hb19
      · simp only [max_eq_right hb19]
        norm_num [E]
        linarith only [hg0, hg1, hg2]
      · simp only [max_eq_left hb19.le]
        norm_num [E]
        linarith only [hg0, hg1, hg2]
    · simp only [max_eq_left hb16.le]
      rcases le_or_gt 0 (((1 - 2 * 1) * a + 1 * ((1 + (-3) * a + (-1) * s) - a) + 1 * ((1 + (-3) * a + (-1) * s) - (1 - 1 * (1 + (-3) * a + (-1) * s) - (3 - 1) * (s) + 2 * a))) / (1 + 1)) with hb19 | hb19
      · simp only [max_eq_right hb19]
        norm_num [E]
        linarith only [hg0, hg1, hg2]
      · simp only [max_eq_left hb19.le]
        norm_num [E]
        linarith only [hg0, hg1, hg2]
  have htop : P s ≤ P (E 0) := by simp [E]
  have hbot : P (E 37) ≤ 0 := by
    have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
    simpa [E] using hzero.le
  linear_combination htop + hbot +
    (5251 / 100000) * hr0 +
    (5251 / 100000) * hr1 +
    (153539 / 500000) * hr2 +
    (58601 / 1000000) * hr3 +
    (58601 / 1000000) * hr4 +
    (58601 / 1000000) * hr5 +
    (117203 / 1000000) * hr6 +
    (78387 / 200000) * hr7 +
    (58601 / 1000000) * hr8 +
    (56317 / 250000) * hr9 +
    (5251 / 100000) * hr10 +
    (5251 / 100000) * hr11 +
    (10607 / 62500) * hr12 +
    (163621 / 1000000) * hr13 +
    (307077 / 1000000) * ht0 +
    (307077 / 1000000) * ht1 +
    (94937 / 500000) * ht2 +
    (88889 / 200000) * ht3 +
    (1 / 1000000) * hm3 +
    (29301 / 500000) * hm10 +
    (1 / 1000000) * hm11 +
    (52507 / 1000000) * hm16 +
    (1 / 500000) * hm17 +
    (1 / 1000000) * hm20 +
    (1 / 500000) * hm30 +
    (3 / 1000000) * hm32 +
    (1 / 1000000) * hm34 + hbudget

set_option maxHeartbeats 8000000 in
private theorem strictWedgeCell1 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hanchor : 1 / 12 < P (23 / 60))
    (hg0 : 0 ≤ 24 + (-1045) * a + 280 * s)
    (hg1 : 0 ≤ 3 + (-36) * a + 4 * s)
    (hg2 : 0 ≤ 27 + (-70) * s)
    (hg3 : 0 ≤ (-1) + 8 * a) : P s < (4 * s - 3 / 5) / 11 := by
  have ha24 : 1 / 24 ≤ a := by linarith only [hg0, hg1, hg2, hg3]
  have ha : 0 < a := by linarith only [ha24]
  have hy := leastPositive_actualPeriod hP ha
  let E : ℕ → ℝ
    | 0 => s
    | 1 => (1 / 2) + (-4) * a + s
    | 2 => (1 / 4) + a
    | 3 => (3 / 4) + (-3) * a
    | 4 => 6 * a + (-1) * s
    | 5 => (1 / 2) + 2 * a + (-1) * s
    | 6 => 1 + (-2) * a + (-1) * s
    | 7 => (1 / 4) + (3 / 4) * a
    | 8 => (3 / 4) + (-13 / 4) * a
    | 9 => (-1 / 2) * a + s
    | 10 => (1 / 2) + (-9 / 2) * a + s
    | 11 => (1 / 4) + (1 / 2) * a
    | 12 => (3 / 4) + (-7 / 2) * a
    | 13 => (11 / 2) * a + (-1) * s
    | 14 => (1 / 2) + (3 / 2) * a + (-1) * s
    | 15 => (1 / 4) + (1 / 4) * a
    | 16 => (3 / 4) + (-15 / 4) * a
    | 17 => (-1) * a + s
    | 18 => (1 / 2) + (-5) * a + s
    | 19 => (1 / 4)
    | 20 => (3 / 4) + (-4) * a
    | 21 => 5 * a + (-1) * s
    | 22 => (1 / 2) + a + (-1) * s
    | 23 => 1 + (-3) * a + (-1) * s
    | 24 => (1 / 4) + (-1 / 4) * a
    | 25 => (3 / 4) + (-17 / 4) * a
    | 26 => (-3 / 2) * a + s
    | 27 => (1 / 2) + (-11 / 2) * a + s
    | 28 => (1 / 4) + (-1 / 2) * a
    | 29 => (3 / 4) + (-9 / 2) * a
    | 30 => (9 / 2) * a + (-1) * s
    | 31 => (1 / 2) + (1 / 2) * a + (-1) * s
    | 32 => (1 / 4) + (-3 / 4) * a
    | 33 => (3 / 4) + (-19 / 4) * a
    | 34 => (-2) * a + s
    | 35 => (1 / 2) + (-6) * a + s
    | _ => a
  have hr0 : (P (E 15) - P (E 32)) + (P (E 16) - P (E 33)) ≤
      a / 2 + max 0 (((1 / 4) + (1 / 4) * a) + ((3 / 4) + (-15 / 4) * a) - (1 + a) / 2) := by
    have h := T7.cap420 U S P a _ a hP h420 hanchor ha24 hy ((1 / 4) + (1 / 4) * a) ((3 / 4) + (-15 / 4) * a)
      (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    have ht := wedge_clip_le (b := E 32) (t := E 15) (u := ((1 / 4) + (1 / 4) * a)) (Y := a) hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E])
    have hu := wedge_clip_le (b := E 33) (t := E 16) (u := ((3 / 4) + (-15 / 4) * a)) (Y := a) hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E])
    linarith only [h, ht, hu]
  have hr1 : (P (E 7) - P (E 24)) + (P (E 24) - P (E 36)) ≤
      a / 2 + max 0 (((1 / 4) + (3 / 4) * a) + ((1 / 4) + (-1 / 4) * a) - (1 + a) / 2) := by
    have h := T7.cap420 U S P a _ a hP h420 hanchor ha24 hy ((1 / 4) + (3 / 4) * a) ((1 / 4) + (-1 / 4) * a)
      (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    have ht := wedge_clip_le (b := E 24) (t := E 7) (u := ((1 / 4) + (3 / 4) * a)) (Y := a) hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E])
    have hu := wedge_clip_le (b := E 36) (t := E 24) (u := ((1 / 4) + (-1 / 4) * a)) (Y := a) hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E])
    linarith only [h, ht, hu]
  have hr2 : (P (E 9) - P (E 26)) + (P (E 22) - P (E 36)) ≤
      a / 2 + max 0 (((-1 / 2) * a + s) + ((1 / 2) + a + (-1) * s) - (1 + a) / 2) := by
    have h := T7.cap420 U S P a _ a hP h420 hanchor ha24 hy ((-1 / 2) * a + s) ((1 / 2) + a + (-1) * s)
      (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    have ht := wedge_clip_le (b := E 26) (t := E 9) (u := ((-1 / 2) * a + s)) (Y := a) hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E])
    have hu := wedge_clip_le (b := E 36) (t := E 22) (u := ((1 / 2) + a + (-1) * s)) (Y := a) hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E])
    linarith only [h, ht, hu]
  have hr3 : (P (E 26) - P (E 36)) + (P (E 5) - P (E 22)) ≤
      a / 2 + max 0 (((-3 / 2) * a + s) + ((1 / 2) + 2 * a + (-1) * s) - (1 + a) / 2) := by
    have h := T7.cap420 U S P a _ a hP h420 hanchor ha24 hy ((-3 / 2) * a + s) ((1 / 2) + 2 * a + (-1) * s)
      (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    have ht := wedge_clip_le (b := E 36) (t := E 26) (u := ((-3 / 2) * a + s)) (Y := a) hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E])
    have hu := wedge_clip_le (b := E 22) (t := E 5) (u := ((1 / 2) + 2 * a + (-1) * s)) (Y := a) hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E])
    linarith only [h, ht, hu]
  have hr4 : 1 * (P (E 0) - P (E 1)) + (P (E 5) - P (E 6)) ≤
      1 * E 0 + 2 * a - (1 * E 1 + 2 * a) + max 0 (1 - (1 * E 0 + 2 * a) - E 6) + max 0 (E 5 - 1 + (1 * E 1 + 2 * a)) := by
    have h := reflectRow (h := 1) hP.toIsProfile hP.omits hy (by decide) 2
      (bot := E 1) (top := E 0) (b := E 6) (t := E 5)
      (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    norm_num at h ⊢
    exact h
  have hr5 : 1 * (P (E 1) - P (E 2)) + (P (E 3) - P (E 5)) ≤
      1 * E 1 + 2 * a - (1 * E 2 + 2 * a) + max 0 (1 - (1 * E 1 + 2 * a) - E 5) + max 0 (E 3 - 1 + (1 * E 2 + 2 * a)) := by
    have h := reflectRow (h := 1) hP.toIsProfile hP.omits hy (by decide) 2
      (bot := E 2) (top := E 1) (b := E 5) (t := E 3)
      (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    norm_num at h ⊢
    exact h
  have hr6 : 1 * (P (E 2) - P (E 3)) + (P (E 2) - P (E 3)) ≤
      1 * E 2 + 2 * a - (1 * E 3 + 2 * a) + max 0 (1 - (1 * E 2 + 2 * a) - E 3) + max 0 (E 2 - 1 + (1 * E 3 + 2 * a)) := by
    have h := reflectRow (h := 1) hP.toIsProfile hP.omits hy (by decide) 2
      (bot := E 3) (top := E 2) (b := E 3) (t := E 2)
      (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    norm_num at h ⊢
    exact h
  have hr7 : 3 * (P (E 34) - P (E 36)) + (P (E 3) - P (E 7)) ≤
      3 * E 34 + 2 * a - (3 * E 36 + 2 * a) + max 0 (1 - (3 * E 34 + 2 * a) - E 7) + max 0 (E 3 - 1 + (3 * E 36 + 2 * a)) := by
    have h := reflectRow (h := 3) hP.toIsProfile hP.omits hy (by decide) 2
      (bot := E 36) (top := E 34) (b := E 7) (t := E 3)
      (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    norm_num at h ⊢
    exact h
  have hr8 : 5 * (P (E 34) - P (E 36)) + (P (E 3) - P (E 9)) ≤
      5 * E 34 + 0 * a - (5 * E 36 + 0 * a) + max 0 (1 - (5 * E 34 + 0 * a) - E 9) + max 0 (E 3 - 1 + (5 * E 36 + 0 * a)) := by
    have h := reflectRow (h := 5) hP.toIsProfile hP.omits hy (by decide) 0
      (bot := E 36) (top := E 34) (b := E 9) (t := E 3)
      (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    norm_num at h ⊢
    exact h
  have hr9 : 1 * (P (E 17) - P (E 34)) + (3 - 1) * (P (E 0) - P (E 17)) ≤
      a + max 0 (((1 - 2 * 1) * a + 1 * a + 1 * (((-1) * a + s) - (1 - 1 * ((-1) * a + s) - (3 - 1) * (s) + 2 * a))) / (1 + 1)) / 8 := by
    have h := wedge_repeated_le (j := 1) (u := ((-1) * a + s)) (v := (s)) (W := a)
      hP h420 hy (by decide) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
      (by linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
      (by intro hj; norm_num at hj) (by apply min_eq_left; norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    have ht := wedge_clip_le (b := E 34) (t := E 17) (u := ((-1) * a + s)) (Y := a) hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E])
    have hv := wedge_clip_le (b := E 17) (t := E 0) (u := (s)) (Y := a) hP.toIsProfile (by norm_num [E]) (by norm_num [E])
    norm_num at h ht hv ⊢
    linarith only [h, ht, hv]
  have hr10 : 2 * (P (E 6) - P (E 23)) + (3 - 2) * (P (E 0) - P (E 17)) ≤
      a + max 0 (((1 - 2 * 2) * a + 2 * a + 2 * ((1 + (-2) * a + (-1) * s) - (1 - 2 * (1 + (-2) * a + (-1) * s) - (3 - 2) * (s) + 2 * a))) / (2 + 1)) / 8 := by
    have h := wedge_repeated_le (j := 2) (u := (1 + (-2) * a + (-1) * s)) (v := (s)) (W := a)
      hP h420 hy (by decide) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
      (by linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
      (by intro _; linarith only [hg0, hg1, hg2, hg3]) (by apply min_eq_left; norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    have ht := wedge_clip_le (b := E 23) (t := E 6) (u := (1 + (-2) * a + (-1) * s)) (Y := a) hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E])
    have hv := wedge_clip_le (b := E 17) (t := E 0) (u := (s)) (Y := a) hP.toIsProfile (by norm_num [E]) (by norm_num [E])
    norm_num at h ht hv ⊢
    linarith only [h, ht, hv]
  have hr11 : 1 * (P (E 23) - P (E 36)) + (3 - 1) * (P (E 0) - P (E 17)) ≤
      a + max 0 (((1 - 2 * 1) * a + 1 * ((1 + (-3) * a + (-1) * s) - a) + 1 * ((1 + (-3) * a + (-1) * s) - (1 - 1 * (1 + (-3) * a + (-1) * s) - (3 - 1) * (s) + 2 * a))) / (1 + 1)) / 8 := by
    have h := wedge_repeated_le (j := 1) (u := (1 + (-3) * a + (-1) * s)) (v := (s)) (W := ((1 + (-3) * a + (-1) * s) - a))
      hP h420 hy (by decide) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
      (by linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
      (by intro hj; norm_num at hj) (by apply min_eq_right; norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    have ht := wedge_clip_le (b := E 36) (t := E 23) (u := (1 + (-3) * a + (-1) * s)) (Y := a) hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E])
    have hv := wedge_clip_le (b := E 17) (t := E 0) (u := (s)) (Y := a) hP.toIsProfile (by norm_num [E]) (by norm_num [E])
    norm_num at h ht hv ⊢
    linarith only [h, ht, hv]
  have ht0 : P (E 32) - P (E 33) ≤ P (E 15) - P (E 16) := by
    exact wedge_translate_le (bot := E 33) (top := E 32) (b := E 16) (t := E 15)
      hP.toIsProfile hy 1 (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
      (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
  have ht1 : P (E 33) - P (E 34) ≤ P (E 16) - P (E 17) := by
    exact wedge_translate_le (bot := E 34) (top := E 33) (b := E 17) (t := E 16)
      hP.toIsProfile hy 1 (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
      (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3]) (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
  have hm0 : P (E 2) ≤ P (E 0) :=
    profile_monotone hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
  have hm3 : P (E 5) ≤ P (E 3) :=
    profile_monotone hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
  have hm5 : P (E 6) ≤ P (E 5) :=
    profile_monotone hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
  have hm15 : P (E 17) ≤ P (E 15) :=
    profile_monotone hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
  have hm23 : P (E 32) ≤ P (E 23) :=
    profile_monotone hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
  have hm34 : P (E 36) ≤ P (E 34) :=
    profile_monotone hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
  have hbudget : (53567 / 250000) * (a / 2 + max 0 (((1 / 4) + (1 / 4) * a) + ((3 / 4) + (-15 / 4) * a) - (1 + a) / 2)) +
      (427 / 3125) * (a / 2 + max 0 (((1 / 4) + (3 / 4) * a) + ((1 / 4) + (-1 / 4) * a) - (1 + a) / 2)) +
      (13729 / 250000) * (a / 2 + max 0 (((-1 / 2) * a + s) + ((1 / 2) + a + (-1) * s) - (1 + a) / 2)) +
      (13729 / 250000) * (a / 2 + max 0 (((-3 / 2) * a + s) + ((1 / 2) + 2 * a + (-1) * s) - (1 + a) / 2)) +
      (315501 / 1000000) * (1 * E 0 + 2 * a - (1 * E 1 + 2 * a) + max 0 (1 - (1 * E 0 + 2 * a) - E 6) + max 0 (E 5 - 1 + (1 * E 1 + 2 * a))) +
      (315501 / 1000000) * (1 * E 1 + 2 * a - (1 * E 2 + 2 * a) + max 0 (1 - (1 * E 1 + 2 * a) - E 5) + max 0 (E 3 - 1 + (1 * E 2 + 2 * a))) +
      (631 / 4000) * (1 * E 2 + 2 * a - (1 * E 3 + 2 * a) + max 0 (1 - (1 * E 2 + 2 * a) - E 3) + max 0 (E 2 - 1 + (1 * E 3 + 2 * a))) +
      (427 / 3125) * (3 * E 34 + 2 * a - (3 * E 36 + 2 * a) + max 0 (1 - (3 * E 34 + 2 * a) - E 7) + max 0 (E 3 - 1 + (3 * E 36 + 2 * a))) +
      (13729 / 250000) * (5 * E 34 + 0 * a - (5 * E 36 + 0 * a) + max 0 (1 - (5 * E 34 + 0 * a) - E 9) + max 0 (E 3 - 1 + (5 * E 36 + 0 * a))) +
      (63991 / 250000) * (a + max 0 (((1 - 2 * 1) * a + 1 * a + 1 * (((-1) * a + s) - (1 - 1 * ((-1) * a + s) - (3 - 1) * (s) + 2 * a))) / (1 + 1)) / 8) +
      (17257 / 500000) * (a + max 0 (((1 - 2 * 2) * a + 2 * a + 2 * ((1 + (-2) * a + (-1) * s) - (1 - 2 * (1 + (-2) * a + (-1) * s) - (3 - 2) * (s) + 2 * a))) / (2 + 1)) / 8) +
      (69029 / 1000000) * (a + max 0 (((1 - 2 * 1) * a + 1 * ((1 + (-3) * a + (-1) * s) - a) + 1 * ((1 + (-3) * a + (-1) * s) - (1 - 1 * (1 + (-3) * a + (-1) * s) - (3 - 1) * (s) + 2 * a))) / (1 + 1)) / 8) < (4 * s - 3 / 5) / 11 := by
    have hb0 : ((1 / 4) + (1 / 4) * a) + ((3 / 4) + (-15 / 4) * a) - (1 + a) / 2 ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    have hb1 : ((1 / 4) + (3 / 4) * a) + ((1 / 4) + (-1 / 4) * a) - (1 + a) / 2 ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    have hb2 : ((-1 / 2) * a + s) + ((1 / 2) + a + (-1) * s) - (1 + a) / 2 ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    have hb3 : ((-3 / 2) * a + s) + ((1 / 2) + 2 * a + (-1) * s) - (1 + a) / 2 ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    have hb4 : 1 - (1 * E 0 + 2 * a) - E 6 ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    have hb5 : E 5 - 1 + (1 * E 1 + 2 * a) ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    have hb6 : 1 - (1 * E 1 + 2 * a) - E 5 ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    have hb7 : E 3 - 1 + (1 * E 2 + 2 * a) ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    have hb8 : 1 - (1 * E 2 + 2 * a) - E 3 ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    have hb9 : E 2 - 1 + (1 * E 3 + 2 * a) ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    have hb11 : 0 ≤ E 3 - 1 + (3 * E 36 + 2 * a) := (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    have hb13 : 0 ≤ E 3 - 1 + (5 * E 36 + 0 * a) := (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    have hb14 : 0 ≤ ((1 - 2 * 1) * a + 1 * a + 1 * (((-1) * a + s) - (1 - 1 * ((-1) * a + s) - (3 - 1) * (s) + 2 * a))) / (1 + 1) := (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    have hb15 : 0 ≤ ((1 - 2 * 2) * a + 2 * a + 2 * ((1 + (-2) * a + (-1) * s) - (1 - 2 * (1 + (-2) * a + (-1) * s) - (3 - 2) * (s) + 2 * a))) / (2 + 1) := (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    have hb16 : ((1 - 2 * 1) * a + 1 * ((1 + (-3) * a + (-1) * s) - a) + 1 * ((1 + (-3) * a + (-1) * s) - (1 - 1 * (1 + (-3) * a + (-1) * s) - (3 - 1) * (s) + 2 * a))) / (1 + 1) ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2, hg3])
    simp only [max_eq_left hb0,
      max_eq_left hb1,
      max_eq_left hb2,
      max_eq_left hb3,
      max_eq_left hb4,
      max_eq_left hb5,
      max_eq_left hb6,
      max_eq_left hb7,
      max_eq_left hb8,
      max_eq_left hb9,
      max_eq_right hb11,
      max_eq_right hb13,
      max_eq_right hb14,
      max_eq_right hb15,
      max_eq_left hb16]
    rcases le_or_gt 0 (1 - (3 * E 34 + 2 * a) - E 7) with hb10 | hb10
    · simp only [max_eq_right hb10]
      rcases le_or_gt 0 (1 - (5 * E 34 + 0 * a) - E 9) with hb12 | hb12
      · simp only [max_eq_right hb12]
        norm_num [E]
        linarith only [hg0, hg1, hg2, hg3]
      · simp only [max_eq_left hb12.le]
        norm_num [E]
        linarith only [hg0, hg1, hg2, hg3]
    · simp only [max_eq_left hb10.le]
      rcases le_or_gt 0 (1 - (5 * E 34 + 0 * a) - E 9) with hb12 | hb12
      · simp only [max_eq_right hb12]
        norm_num [E]
        linarith only [hg0, hg1, hg2, hg3]
      · simp only [max_eq_left hb12.le]
        norm_num [E]
        linarith only [hg0, hg1, hg2, hg3]
  have htop : P s ≤ P (E 0) := by simp [E]
  have hbot : P (E 36) ≤ 0 := by
    have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
    simpa [E] using hzero.le
  linear_combination htop + hbot +
    (53567 / 250000) * hr0 +
    (427 / 3125) * hr1 +
    (13729 / 250000) * hr2 +
    (13729 / 250000) * hr3 +
    (315501 / 1000000) * hr4 +
    (315501 / 1000000) * hr5 +
    (631 / 4000) * hr6 +
    (427 / 3125) * hr7 +
    (13729 / 250000) * hr8 +
    (63991 / 250000) * hr9 +
    (17257 / 500000) * hr10 +
    (69029 / 1000000) * hr11 +
    (214267 / 1000000) * ht0 +
    (85707 / 200000) * ht1 +
    (1 / 1000000) * hm0 +
    (191557 / 1000000) * hm3 +
    (246473 / 1000000) * hm5 +
    (1 / 1000000) * hm15 +
    (1 / 1000000) * hm23 +
    (1 / 1000000) * hm34 + hbudget

set_option maxHeartbeats 8000000 in
private theorem strictWedgeCell2 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hanchor : 1 / 12 < P (23 / 60))
    (hg0 : 0 ≤ 24 + (-1045) * a + 280 * s)
    (hg1 : 0 ≤ 27 + (-70) * s)
    (hg2 : 0 ≤ (-3) + 36 * a + (-4) * s) : P s < (4 * s - 3 / 5) / 11 := by
  have ha24 : 1 / 24 ≤ a := by linarith only [hg0, hg1, hg2]
  have ha : 0 < a := by linarith only [ha24]
  have hy := leastPositive_actualPeriod hP ha
  let E : ℕ → ℝ
    | 0 => s
    | 1 => (1 / 2) + (-4) * a + s
    | 2 => (1 / 4) + a
    | 3 => 6 * a + (-1) * s
    | 4 => (3 / 4) + (-3) * a
    | 5 => (1 / 2) + 2 * a + (-1) * s
    | 6 => 1 + (-2) * a + (-1) * s
    | 7 => (1 / 4) + (3 / 4) * a
    | 8 => (3 / 4) + (-13 / 4) * a
    | 9 => (-1 / 2) * a + s
    | 10 => (1 / 2) + (-9 / 2) * a + s
    | 11 => (1 / 4) + (1 / 2) * a
    | 12 => (11 / 2) * a + (-1) * s
    | 13 => (3 / 4) + (-7 / 2) * a
    | 14 => (1 / 2) + (3 / 2) * a + (-1) * s
    | 15 => (1 / 4) + (1 / 4) * a
    | 16 => (3 / 4) + (-15 / 4) * a
    | 17 => (-1) * a + s
    | 18 => (1 / 2) + (-5) * a + s
    | 19 => (1 / 4)
    | 20 => 5 * a + (-1) * s
    | 21 => (3 / 4) + (-4) * a
    | 22 => (1 / 2) + a + (-1) * s
    | 23 => 1 + (-3) * a + (-1) * s
    | 24 => (1 / 4) + (-1 / 4) * a
    | 25 => (3 / 4) + (-17 / 4) * a
    | 26 => (-3 / 2) * a + s
    | 27 => (1 / 2) + (-11 / 2) * a + s
    | 28 => (1 / 4) + (-1 / 2) * a
    | 29 => (9 / 2) * a + (-1) * s
    | 30 => (3 / 4) + (-9 / 2) * a
    | 31 => (1 / 2) + (1 / 2) * a + (-1) * s
    | 32 => (1 / 4) + (-3 / 4) * a
    | 33 => (3 / 4) + (-19 / 4) * a
    | 34 => (-2) * a + s
    | 35 => (1 / 2) + (-6) * a + s
    | _ => a
  have hr0 : (P (E 24) - P (E 36)) + (P (E 8) - P (E 25)) ≤
      a / 2 + max 0 (((1 / 4) + (-1 / 4) * a) + ((3 / 4) + (-13 / 4) * a) - (1 + a) / 2) := by
    have h := T7.cap420 U S P a _ a hP h420 hanchor ha24 hy ((1 / 4) + (-1 / 4) * a) ((3 / 4) + (-13 / 4) * a)
      (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have ht := wedge_clip_le (b := E 36) (t := E 24) (u := ((1 / 4) + (-1 / 4) * a)) (Y := a) hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E])
    have hu := wedge_clip_le (b := E 25) (t := E 8) (u := ((3 / 4) + (-13 / 4) * a)) (Y := a) hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E])
    linarith only [h, ht, hu]
  have hr1 : (P (E 16) - P (E 33)) + (P (E 16) - P (E 33)) ≤
      a / 2 + max 0 (((3 / 4) + (-15 / 4) * a) + ((3 / 4) + (-15 / 4) * a) - (1 + a) / 2) := by
    have h := T7.cap420 U S P a _ a hP h420 hanchor ha24 hy ((3 / 4) + (-15 / 4) * a) ((3 / 4) + (-15 / 4) * a)
      (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have ht := wedge_clip_le (b := E 33) (t := E 16) (u := ((3 / 4) + (-15 / 4) * a)) (Y := a) hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E])
    have hu := wedge_clip_le (b := E 33) (t := E 16) (u := ((3 / 4) + (-15 / 4) * a)) (Y := a) hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E])
    linarith only [h, ht, hu]
  have hr2 : 1 * (P (E 0) - P (E 1)) + (P (E 5) - P (E 6)) ≤
      1 * E 0 + 2 * a - (1 * E 1 + 2 * a) + max 0 (1 - (1 * E 0 + 2 * a) - E 6) + max 0 (E 5 - 1 + (1 * E 1 + 2 * a)) := by
    have h := reflectRow (h := 1) hP.toIsProfile hP.omits hy (by decide) 2
      (bot := E 1) (top := E 0) (b := E 6) (t := E 5)
      (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
    norm_num at h ⊢
    exact h
  have hr3 : 1 * (P (E 0) - P (E 2)) + (P (E 4) - P (E 6)) ≤
      1 * E 0 + 2 * a - (1 * E 2 + 2 * a) + max 0 (1 - (1 * E 0 + 2 * a) - E 6) + max 0 (E 4 - 1 + (1 * E 2 + 2 * a)) := by
    have h := reflectRow (h := 1) hP.toIsProfile hP.omits hy (by decide) 2
      (bot := E 2) (top := E 0) (b := E 6) (t := E 4)
      (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
    norm_num at h ⊢
    exact h
  have hr4 : 1 * (P (E 1) - P (E 4)) + (P (E 2) - P (E 5)) ≤
      1 * E 1 + 2 * a - (1 * E 4 + 2 * a) + max 0 (1 - (1 * E 1 + 2 * a) - E 5) + max 0 (E 2 - 1 + (1 * E 4 + 2 * a)) := by
    have h := reflectRow (h := 1) hP.toIsProfile hP.omits hy (by decide) 2
      (bot := E 4) (top := E 1) (b := E 5) (t := E 2)
      (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
    norm_num at h ⊢
    exact h
  have hr5 : 4 * (P (E 34) - P (E 35)) + (P (E 6) - P (E 8)) ≤
      4 * E 34 + 1 * a - (4 * E 35 + 1 * a) + max 0 (1 - (4 * E 34 + 1 * a) - E 8) + max 0 (E 6 - 1 + (4 * E 35 + 1 * a)) := by
    have h := reflectRow (h := 4) hP.toIsProfile hP.omits hy (by decide) 1
      (bot := E 35) (top := E 34) (b := E 8) (t := E 6)
      (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
    norm_num at h ⊢
    exact h
  have hr6 : 4 * (P (E 34) - P (E 36)) + (P (E 4) - P (E 8)) ≤
      4 * E 34 + 1 * a - (4 * E 36 + 1 * a) + max 0 (1 - (4 * E 34 + 1 * a) - E 8) + max 0 (E 4 - 1 + (4 * E 36 + 1 * a)) := by
    have h := reflectRow (h := 4) hP.toIsProfile hP.omits hy (by decide) 1
      (bot := E 36) (top := E 34) (b := E 8) (t := E 4)
      (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
    norm_num at h ⊢
    exact h
  have hr7 : 1 * (P (E 17) - P (E 34)) + (3 - 1) * (P (E 0) - P (E 17)) ≤
      a + max 0 (((1 - 2 * 1) * a + 1 * a + 1 * (((-1) * a + s) - (1 - 1 * ((-1) * a + s) - (3 - 1) * (s) + 2 * a))) / (1 + 1)) / 8 := by
    have h := wedge_repeated_le (j := 1) (u := ((-1) * a + s)) (v := (s)) (W := a)
      hP h420 hy (by decide) (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
      (by linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
      (by intro hj; norm_num at hj) (by apply min_eq_left; norm_num [E]; linarith only [hg0, hg1, hg2])
    have ht := wedge_clip_le (b := E 34) (t := E 17) (u := ((-1) * a + s)) (Y := a) hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E])
    have hv := wedge_clip_le (b := E 17) (t := E 0) (u := (s)) (Y := a) hP.toIsProfile (by norm_num [E]) (by norm_num [E])
    norm_num at h ht hv ⊢
    linarith only [h, ht, hv]
  have ht0 : P (E 33) - P (E 34) ≤ P (E 16) - P (E 17) := by
    exact wedge_translate_le (bot := E 34) (top := E 33) (b := E 17) (t := E 16)
      hP.toIsProfile hy 1 (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
      (by norm_num [E]; linarith only [hg0, hg1, hg2]) (by norm_num [E]; linarith only [hg0, hg1, hg2])
  have hm4 : P (E 6) ≤ P (E 4) :=
    profile_monotone hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2])
  have hm24 : P (E 25) ≤ P (E 24) :=
    profile_monotone hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2])
  have hm35 : P (E 35) - P (E 36) ≤ E 35 - E 36 :=
    profile_sub_le hP.toIsProfile (by norm_num [E]; linarith only [hg0, hg1, hg2])
  have hbudget : (1 / 5) * (a / 2 + max 0 (((1 / 4) + (-1 / 4) * a) + ((3 / 4) + (-13 / 4) * a) - (1 + a) / 2)) +
      (1 / 5) * (a / 2 + max 0 (((3 / 4) + (-15 / 4) * a) + ((3 / 4) + (-15 / 4) * a) - (1 + a) / 2)) +
      (1 / 10) * (1 * E 0 + 2 * a - (1 * E 1 + 2 * a) + max 0 (1 - (1 * E 0 + 2 * a) - E 6) + max 0 (E 5 - 1 + (1 * E 1 + 2 * a))) +
      (1 / 10) * (1 * E 0 + 2 * a - (1 * E 2 + 2 * a) + max 0 (1 - (1 * E 0 + 2 * a) - E 6) + max 0 (E 4 - 1 + (1 * E 2 + 2 * a))) +
      (1 / 10) * (1 * E 1 + 2 * a - (1 * E 4 + 2 * a) + max 0 (1 - (1 * E 1 + 2 * a) - E 5) + max 0 (E 2 - 1 + (1 * E 4 + 2 * a))) +
      (17857 / 500000) * (4 * E 34 + 1 * a - (4 * E 35 + 1 * a) + max 0 (1 - (4 * E 34 + 1 * a) - E 8) + max 0 (E 6 - 1 + (4 * E 35 + 1 * a))) +
      (82143 / 500000) * (4 * E 34 + 1 * a - (4 * E 36 + 1 * a) + max 0 (1 - (4 * E 34 + 1 * a) - E 8) + max 0 (E 4 - 1 + (4 * E 36 + 1 * a))) +
      (2 / 5) * (a + max 0 (((1 - 2 * 1) * a + 1 * a + 1 * (((-1) * a + s) - (1 - 1 * ((-1) * a + s) - (3 - 1) * (s) + 2 * a))) / (1 + 1)) / 8) +
      (17857 / 125000) * (E 35 - E 36) < (4 * s - 3 / 5) / 11 := by
    have hb0 : ((1 / 4) + (-1 / 4) * a) + ((3 / 4) + (-13 / 4) * a) - (1 + a) / 2 ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have hb1 : ((3 / 4) + (-15 / 4) * a) + ((3 / 4) + (-15 / 4) * a) - (1 + a) / 2 ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have hb2 : 1 - (1 * E 0 + 2 * a) - E 6 ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have hb3 : E 5 - 1 + (1 * E 1 + 2 * a) ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have hb4 : E 4 - 1 + (1 * E 2 + 2 * a) ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have hb5 : 1 - (1 * E 1 + 2 * a) - E 5 ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have hb6 : E 2 - 1 + (1 * E 4 + 2 * a) ≤ 0 := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have hb7 : 0 ≤ 1 - (4 * E 34 + 1 * a) - E 8 := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have hb9 : 0 ≤ E 4 - 1 + (4 * E 36 + 1 * a) := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    have hb10 : 0 ≤ ((1 - 2 * 1) * a + 1 * a + 1 * (((-1) * a + s) - (1 - 1 * ((-1) * a + s) - (3 - 1) * (s) + 2 * a))) / (1 + 1) := (by norm_num [E]; linarith only [hg0, hg1, hg2])
    simp only [max_eq_left hb0,
      max_eq_left hb1,
      max_eq_left hb2,
      max_eq_left hb3,
      max_eq_left hb4,
      max_eq_left hb5,
      max_eq_left hb6,
      max_eq_right hb7,
      max_eq_right hb9,
      max_eq_right hb10]
    rcases le_or_gt 0 (E 6 - 1 + (4 * E 35 + 1 * a)) with hb8 | hb8
    · simp only [max_eq_right hb8]
      norm_num [E]
      linarith only [hg0, hg1, hg2]
    · simp only [max_eq_left hb8.le]
      norm_num [E]
      linarith only [hg0, hg1, hg2]
  have htop : P s ≤ P (E 0) := by simp [E]
  have hbot : P (E 36) ≤ 0 := by
    have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
    simpa [E] using hzero.le
  linear_combination htop + hbot +
    (1 / 5) * hr0 +
    (1 / 5) * hr1 +
    (1 / 10) * hr2 +
    (1 / 10) * hr3 +
    (1 / 10) * hr4 +
    (17857 / 500000) * hr5 +
    (82143 / 500000) * hr6 +
    (2 / 5) * hr7 +
    (2 / 5) * ht0 +
    (82143 / 500000) * hm4 +
    (1 / 5) * hm24 +
    (17857 / 125000) * hm35 + hbudget

/-- The translated comparisons rule out equality throughout the unit donor wedge. -/
theorem eighth_ramp_wedge {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : EighthRampData U S P a s) (hT : 1 / 12 < P (23 / 60))
    (hlo : 1 - 2 * s + 2 * ((4 * s - 3 / 5) / 11) ≤ 13 * a / 4)
    (hhi : 19 * a ≤ 8 * (s - (4 * s - 3 / 5) / 11)) : False := by
  apply D.hm.ge.not_gt
  rcases le_or_gt a (1 / 8) with h | h
  · exact strictWedgeCell0 D.hP D.hD hT (by linarith only [h])
      (by linarith only [D.hu]) (by linarith only [hlo])
  rcases le_or_gt 0 (3 - 36 * a + 4 * s) with hmid | hmid
  · exact strictWedgeCell1 D.hP D.hD hT (by linarith only [hhi]) (by linarith only [hmid])
      (by linarith only [D.hu]) (by linarith only [h])
  · exact strictWedgeCell2 D.hP D.hD hT (by linarith only [hhi])
      (by linarith only [D.hu]) (by linarith only [hmid])

end Erdos361.Reciprocal
