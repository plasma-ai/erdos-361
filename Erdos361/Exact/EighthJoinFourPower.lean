module

public import Erdos361.Exact.EighthJoinSmallTypes
import all Erdos361.Exact.SevenEndHighEquality
import Erdos361.UpperBound.Rows.Row3.PowerIndex
import Erdos361.UpperBound.Rows.Row19.SplitWords
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Two forbidden periods and the fivefold projection at 23/60 -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Reverse three windows with either one common period, or the
minimum period between two windows of a larger period. -/
theorem eighth_join_four_gaps (D : EighthJoinData U S P a)
    (hl : 1 / 12 ≤ a) (hu : a < 1 / 11) (hc : LongThirdCap U S P) :
    P (1 / 9) ≤ P (1 / 10) ∧ P (1 / 6 - a / 2) ≤ P (1 / 5 - a) := by
  have hgap {L R : ℝ} (hL : 0 < L) (hLR : L ≤ R)
      (hcase : L = 1 / 10 ∧ R = 1 / 9 ∨ L = 1 / 5 - a ∧ R = 1 / 6 - a / 2) :
      P R ≤ P L := by
    by_contra! h
    obtain ⟨y, Y, hY, hY', hy⟩ := open_period D.hP hL hLR h
    obtain ⟨z, Z, hz, hzy, htop, htrim, hzero⟩ :
        ∃ (z : ℕ → ℕ) (Z : ℝ), IsActualPeriod U S z Z ∧ Z ≤ Y ∧
          2 * Y + Z < 1 / 3 ∧ Y + Z > 1 / 5 ∧
          min (23 / 60) ((1 + 3 * Y + 2 * Z) / 4) - 2 * Y - Z ≤ a := by
      rcases hcase with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · refine ⟨y, Y, hy, le_rfl, by linarith, by linarith, ?_⟩
        linarith [min_le_right (23 / 60 : ℝ) ((1 + 3 * Y + 2 * Y) / 4)]
      · refine ⟨_, a, leastPositive_actualPeriod D.hP (by linarith),
          by linarith, by linarith, by linarith, ?_⟩
        linarith [min_le_left (23 / 60 : ℝ) ((1 + 3 * Y + 2 * a) / 4)]
    let t := min (23 / 60) ((1 + 3 * Y + 2 * Z) / 4)
    have ht : t ≤ 23 / 60 := min_le_left _ _
    have ht' : t ≤ (1 + 3 * Y + 2 * Z) / 4 := min_le_right _ _
    have ht₀ : 1 / 3 ≤ t := le_min (by norm_num) (by linarith [hy.pos])
    have houter := hc hy t (t - Y - Z) (by linarith) (by linarith [hy.pos]) (by linarith)
    have hinner := hc hz (t - Y) (t - Y) (by linarith [hz.pos]) (by linarith [hz.pos])
      (by linarith)
    have h₀ := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (t - Y - Z - Y)
      (by change t - 2 * Y - Z ≤ a at hzero; linarith)
    unfold windowMass at houter hinner
    have hsub := profile_sub_le D.hP.toIsProfile ht
    rcases min_choice (23 / 60 : ℝ) ((1 + 3 * Y + 2 * Z) / 4) with he | he <;>
      change t = _ at he <;> linarith only [he, hsub, D.hm, h₀, houter, hinner, htop, htrim]
  exact ⟨hgap (by norm_num) (by norm_num) (Or.inl ⟨rfl, rfl⟩),
    hgap (by linarith) (by linarith) (Or.inr ⟨rfl, rfl⟩)⟩

/-- In order eight the fifth sum already reaches the target as
soon as any nonzero label occurs. -/
private theorem eighth_join_four_eight {C : Finset (ZMod 8)} {m : ℕ}
    (hz : 0 ∈ C) (hc : 2 ≤ C.card) : ((4620 * m : ℕ) : ZMod 8) ∈ 5 • C := by
  obtain ⟨c, h⟩ := Finset.card_pos.mp (show 0 < (C.erase 0).card by
    rw [Finset.card_erase_of_mem hz]
    omega)
  obtain ⟨h₀, h⟩ := Finset.mem_erase.mp h
  have hh : ∀ w c : ZMod 8, c ≠ 0 →
      4620 * w = 0 ∨ 4620 * w = c ∨ 4620 * w = c + c ∨
      4620 * w = (c + c) + (c + c) := by decide +kernel
  have hzero : 0 ∈ C + C := by simpa using Finset.add_mem_add hz hz
  have hone : c ∈ C + C := by simpa using Finset.add_mem_add h hz
  have htwo := Finset.add_mem_add h h
  rw [show (5 : ℕ) = 2 + 2 + 1 by rfl, add_smul, add_smul, two_smul, one_smul,
    Nat.cast_mul, Nat.cast_ofNat]
  rcases hh m c h₀ with he | he | he | he <;> rw [he]
  · simpa using Finset.add_mem_add (Finset.add_mem_add hzero hzero) hz
  · simpa using Finset.add_mem_add (Finset.add_mem_add hone hzero) hz
  · simpa using Finset.add_mem_add (Finset.add_mem_add htwo hzero) hz
  · simpa using Finset.add_mem_add (Finset.add_mem_add htwo htwo) hz

/-- A fivefold excess would restrict every remaining interval to
at most four seventeenths of its width. The two gaps then leave
too little room for the mass two periods below the cutoff. -/
theorem eighth_join_four_power (D : EighthJoinData U S P a)
    (hl : 1 / 12 ≤ a) (hu : a < 1 / 11) (hc : LongThirdCap U S P)
    (X : EighthJoinSmallDonor U S P a 4)
    (hw : a / 5 < windowMass P a (23 / 60 - 2 * a)) : False := by
  have hy := leastPositive_actualPeriod D.hP (by linarith)
  obtain ⟨e, T, b, w, C, he, hd, -, hr, -, -, hz, -, hmiss, -, hT, -, hev⟩ :=
    Row3.exists_powerIndexOn (h := 5) (β := 1 / 5) D.hP hy (D.hS.mono fun _ h => h.1)
      (by decide) (by decide) (by norm_num) (by linarith : 0 ≤ 23 / 60 - 2 * a)
      (by norm_num; linarith) (by linarith)
  have he8 : 8 ≤ e := by
    by_contra! h
    interval_cases e <;> exact hd (by decide)
  have h12 : e ≠ 12 := by rintro rfl; exact hd (by decide)
  have hrank : 17 * (C.card : ℝ) ≤ 4 * e := by
    suffices 17 * C.card ≤ 4 * e by exact_mod_cast this
    by_contra! h
    obtain rfl : e = 8 := by omega
    obtain ⟨n, ⟨⟨m, rfl⟩, -⟩, hn, -⟩ := (D.hS.and hev).exists
    rw [← hn] at hmiss
    exact hmiss (eighth_join_four_eight hz (by omega))
  have hA : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ T n → (z : ZMod e) ∈ C := by
    filter_upwards [hev] with n hn z hz hzT
    rw [← hn.2.2.2.2.1, ← ZMod.cast_natCast hn.2.2.2.1 z]
    exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz hzT)
  have hbound (u v : ℝ) (hu₀ : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 23 / 60 - 2 * a) :
      17 * (P v - P u) ≤ 4 * (v - u) := by
    have h := Row19.mul_profile_sub_le_of_labels D.hP.toIsProfile he hT hA hu₀ huv
    rw [min_eq_left hv, max_eq_right (sub_nonneg.mpr huv), max_eq_left (sub_nonpos.mpr hv)] at h
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr he : (0 : ℝ) < e)
    linarith only [h, mul_le_mul_of_nonneg_right hrank (sub_nonneg.mpr huv)]
  obtain ⟨h₁, h₂⟩ := eighth_join_four_gaps D hl hu hc
  have h₀ := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale a le_rfl
  have h₃ := hbound a (1 / 10) D.ha (by linarith) (by linarith)
  have h₄ := hbound (1 / 6 - a / 2) (23 / 60 - 2 * a) (by linarith) (by linarith) le_rfl
  rcases le_total (1 / 9) (1 / 5 - a) with h | h
  · linarith [X.hp, hbound _ _ (by norm_num) h (by linarith)]
  · linarith [X.hp, profile_monotone D.hP.toIsProfile h]

end Erdos361.Reciprocal
