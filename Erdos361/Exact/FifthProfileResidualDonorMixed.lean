module

public import Erdos361.Exact.FifthProfileResidualDonorRows
import Erdos361.UpperBound.Outer.LowBands.TerminalMixedRows
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Five top rows and one terminal row at the fifth join

The three budgets use the same two masses. Taking the minimum of
their excesses lets us pass first to the profile and then to the
limit as the correction on the row densities tends to zero.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

private theorem fifth_donor_rank_costs {d j j' : ℕ}
    (hd : 0 < d) (hm : ¬ d ∣ 420) (hj : 1 ≤ j) (hj' : 1 ≤ j')
    (hrank : 5 * (j - 1) + (j' - 1) + 2 ≤ d) :
    (d < 28 → (5 * (j : ℝ) + j') / d ≤ 3 / 2) ∧
    (28 ≤ d → (5 * (j : ℝ) + j') / d ≤ 8 / 7) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : 5 * (j : ℝ) + j' ≤ d + 4 := by
    exact_mod_cast (show 5 * j + j' ≤ d + 4 by omega)
  have hd₈ : 8 ≤ d := by
    by_contra! h
    interval_cases d <;> norm_num at hm
  constructor
  · intro _
    rw [div_le_iff₀ hdR]
    linarith only [hr, show (8 : ℝ) ≤ d by exact_mod_cast hd₈]
  · intro hd₂₈
    rw [div_le_iff₀ hdR]
    linarith only [hr, show (28 : ℝ) ≤ d by exact_mod_cast hd₂₈]

set_option maxHeartbeats 1000000 in
/-- A mixed word with five terms from the last window and one
from the short prefix gives one of three limiting budgets. -/
theorem fifth_donor_mixed {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : FifthProfileData U S P a s) (hlarge : FifthLargeTop U S)
    (ha : 0 < a) (i : ℕ) (hi : 0 < i) (hlo : (i + (1 : ℝ)) * a < 4 / 21)
    (hhi : 4 / 21 < (i + (2 : ℝ)) * a) (hbud : 6 * (4 / 21) < 1 + (i + (1 : ℝ)) * a) :
    let X := P (4 / 21) - P (4 / 21 - a)
    let Y := P (4 / 21 - i * a)
    let W := 4 / 21 - (i + (1 : ℝ)) * a
    5 * (X / a) + Y / W ≤ 8 / 7 ∨ 10 * (X / a) + Y / W ≤ 3 / 2 ∨ 5 * X + Y ≤ a := by
  intro X Y W
  let x (n : ℕ) := leastPositive (S n)
  let E (n : ℕ) := ⌊(4 / 21 : ℝ) * n⌋₊
  let A (n : ℕ) := (x n : ℝ) / n
  let R (n j : ℕ) := bandRowMass (S n) n (x n) (E n) j
  let C (r n j : ℕ) := correctedBandRowMass (S n) 5 n (x n) (E n) r j
  have hjoin : bandJoin 5 = 4 / 21 := by norm_num [bandJoin, bandBaseline]
  have hA : Tendsto A U (𝓝 a) := D.hP.scale
  have hA₁ := hA.const_mul ((i : ℝ) + 1)
  have hshape : ∀ᶠ n : ℕ in U, 0 < A n ∧ ⌊bandJoin 5 / A n⌋₊ = i + 1 ∧
      ((i : ℝ) + 1) * A n < 4 / 21 ∧ 6 * (4 / 21) < 1 + ((i : ℝ) + 1) * A n := by
    filter_upwards [hA.eventually (lt_mem_nhds ha), hA₁.eventually (gt_mem_nhds hlo),
      (hA.const_mul ((i : ℝ) + 2)).eventually (lt_mem_nhds hhi),
      hA₁.eventually (lt_mem_nhds (show 6 * (4 / 21) - 1 < ((i : ℝ) + 1) * a by linarith))]
      with n hpos hl hu hb
    change 0 < A n at hpos
    change ((i : ℝ) + 1) * A n < 4 / 21 at hl
    change 4 / 21 < ((i : ℝ) + 2) * A n at hu
    change 6 * (4 / 21) - 1 < ((i : ℝ) + 1) * A n at hb
    refine ⟨hpos, ?_, hl, by linarith only [hb]⟩
    rw [hjoin, Nat.floor_eq_iff (by positivity), Nat.cast_add, Nat.cast_one,
      le_div_iff₀ hpos, div_lt_iff₀ hpos]
    exact ⟨hl.le, by linarith only [hu]⟩
  have hxlim : Tendsto (fun n => R n 0) U (𝓝 X) := by
    simpa only [windowMass, Nat.cast_zero, zero_mul, sub_zero] using
      fifth_donor_rows D ha 0 (by norm_num; nlinarith [Nat.cast_nonneg (α := ℝ) i])
  have hylim : Tendsto (fun n => R n i) U (𝓝 Y) := by
    have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
      (4 / 21 - i * a - a) (by linarith)
    simpa only [windowMass, hz, sub_zero] using fifth_donor_rows D ha i hlo
  have hcorrected (r : ℕ) :
      Tendsto (fun n => C r n 0) U (𝓝 (max 0 (X - a / r))) ∧
      Tendsto (fun n => C r n i) U (𝓝 (max 0 (Y - a / r))) := by
    have herr := (tendsto_const_div_atTop_nhds_zero_nat (r : ℝ)).mono_left D.hP.le_atTop
    refine ⟨(tendsto_const_nhds.max (hxlim.sub (hA.div_const r))).congr' ?_, ?_⟩
    · filter_upwards [hshape] with n hn
      have hMn : ⌊bandJoin 5 / ((x n : ℝ) / n)⌋₊ = i + 1 := hn.2.1
      simp [C, correctedBandRowMass, R, A, hMn, hi.ne]
    · have h : Tendsto (fun n => max 0 (R n i - (A n / r + (r : ℝ) / n))) U
          (𝓝 (max 0 (Y - (a / r + 0)))) :=
        tendsto_const_nhds.max (hylim.sub ((hA.div_const r).add herr))
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [hshape] with n hn
      have hMn : ⌊bandJoin 5 / ((x n : ℝ) / n)⌋₊ = i + 1 := hn.2.1
      simp [C, correctedBandRowMass, R, A, hMn]
  let score (b L R : ℝ) :=
    min (5 * (L / b) + R / (4 / 21 - (i + (1 : ℝ)) * b) - 8 / 7)
      (min (10 * (L / b) + R / (4 / 21 - (i + (1 : ℝ)) * b) - 3 / 2) (5 * L + R - b))
  have hscore {l : Filter ℕ} {b L R : ℕ → ℝ} {L' R' : ℝ}
      (hb : Tendsto b l (𝓝 a)) (hL : Tendsto L l (𝓝 L')) (hR : Tendsto R l (𝓝 R')) :
      Tendsto (fun j => score (b j) (L j) (R j)) l (𝓝 (score a L' R')) := by
    have hw : Tendsto (fun j => 4 / 21 - ((i : ℝ) + 1) * b j) l (𝓝 W) :=
      tendsto_const_nhds.sub (hb.const_mul ((i : ℝ) + 1))
    have hL' := hL.div hb ha.ne'
    have hR' := hR.div hw (sub_pos.mpr hlo).ne'
    exact (((hL'.const_mul 5).add hR').sub_const (8 / 7)).min
      ((((hL'.const_mul 10).add hR').sub_const (3 / 2)).min
        (((hL.const_mul 5).add hR).sub hb))
  have hfinite (r : ℕ) (hr : 1 ≤ r) : ∀ᶠ n : ℕ in U, score (A n) (C r n 0) (C r n i) ≤ 0 := by
    filter_upwards [D.hP.le_atTop (eventually_gt_atTop 0), D.hd, D.hx, D.hP.omits,
      fifth_donor_sparse D hlarge, hshape] with n hn hdiv hx hmiss hsparse ⟨hpos, hM, hw, hb⟩
    have hxS : x n ∈ S n := Row2.leastPositive_mem hx
    have hmin (y : ℕ) (hy : y ∈ S n) (hy0 : 0 < y) : x n ≤ y := Nat.sInf_le ⟨hy0, hy⟩
    have hev : Even n := even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hdiv)
    have hmodel : ScalarTerminalMixedRows 5 420 28 r (A n) (C r n) :=
      scalarTerminalMixedRows_of_physical (E := E n) hn hx hxS hmin hmiss hev hdiv hr
        (by simpa only [hjoin] using le_refl (E n)) le_rfl hsparse
    have hwidth : 0 < bandJoin 5 - ⌊bandJoin 5 / A n⌋₊ * A n := by
      rw [hM, hjoin, Nat.cast_add, Nat.cast_one]
      exact sub_pos.mpr hw
    have hslot : 0 < ⌊bandJoin 5 / A n⌋₊ - 1 := by rw [hM, Nat.add_sub_cancel]; exact hi
    have hbudget : (5 : ℝ) * (bandJoin 5 - (0 : ℕ) * A n) +
        1 * (bandJoin 5 - (⌊bandJoin 5 / A n⌋₊ - 1 : ℕ) * A n) < 1 + A n := by
      rw [hM, hjoin, Nat.add_sub_cancel, Nat.cast_zero]
      linarith only [hb]
    have h := hmodel.word_le (i := 0) (r := 5) (u := 1) (large := 8 / 7) (small := 3 / 2)
      hpos hwidth hslot (by decide) (by decide)
      (by simpa only [Nat.cast_ofNat, Nat.cast_one] using hbudget)
      (fun q j j' hq _ hq' hj hj' hrank => by
        simpa only [Nat.cast_ofNat, Nat.cast_one, one_mul] using
          fifth_donor_rank_costs hq hq' hj hj' (by simpa using hrank))
    simp only [score, min_le_iff, sub_nonpos]
    simp only [hM] at h
    simpa only [hjoin, Nat.add_sub_cancel, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_add, one_mul, show (2 : ℝ) * 5 = 10 by norm_num] using h
  have hremove (z : ℝ) (hz : 0 ≤ z) :
      Tendsto (fun r : ℕ => max 0 (z - a / r)) atTop (𝓝 z) := by
    simpa only [sub_zero, max_eq_right hz] using
      (tendsto_const_nhds.max (tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat a)) :
        Tendsto (fun r : ℕ => max 0 (z - a / r)) atTop (𝓝 (max 0 (z - 0))))
  have hx₀ : 0 ≤ X := sub_nonneg.mpr (profile_monotone D.hP.toIsProfile (sub_le_self _ ha.le))
  have hy₀ : 0 ≤ Y := profile_nonneg D.hP.toIsProfile _
  have hlim : score a X Y ≤ 0 := by
    apply le_of_tendsto (hscore tendsto_const_nhds (hremove X hx₀) (hremove Y hy₀))
    filter_upwards [eventually_ge_atTop 1] with r hr
    exact le_of_tendsto (hscore hA (hcorrected r).1 (hcorrected r).2) (hfinite r hr)
  simpa only [score, min_le_iff, sub_nonpos] using hlim

end Erdos361.Reciprocal
