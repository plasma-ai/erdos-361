module

public import Erdos361.UpperBound.General.PhaseRoundingMoment
import Erdos361.UpperBound.Shared.Window
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rounding fees for a coarse top projection -/

@[expose] public section

open MeasureTheory
open scoped Pointwise

namespace Erdos361.Row19

/-- The weights of the offsets in each coarse label sum to at most half its length,
plus one half, by comparing the offsets to the multiples of the coarse step. -/
theorem offsetWeight_le_of_residueCover {e x : ℕ} (he : 0 < e) (hx : 0 < x) (hex : e ∣ x)
    (A : Finset ℕ) (B : Finset (ZMod e))
    (hA : ∀ p ∈ A, p < x ∧ (p : ZMod e) ∈ B) :
    ∑ p ∈ A, (1 - (p : ℝ) / x) ≤ (B.card : ℝ) * ((x : ℝ) / (2 * e) + 1 / 2) := by
  classical
  let m := x / e
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hx hex) he
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmul : m * e = x := Nat.div_mul_cancel hex
  have hmul' : (m : ℝ) * e = x := by exact_mod_cast hmul
  let F (p : ℕ) : ZMod e × ℕ := (p, p / e)
  let g (p : ZMod e × ℕ) : ℝ := 1 - (p.2 : ℝ) / m
  have hinj : Set.InjOn F A := by
    intro p _ q _ h
    have hd : p / e = q / e := congrArg Prod.snd h
    have hr : p % e = q % e := by
      simpa only [F, ZMod.val_natCast] using congrArg (fun z : ZMod e × ℕ => z.1.val) h
    exact Nat.ext_div_modEq hd hr
  have hsub : A.image F ⊆ B ×ˢ Finset.range m := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_product.mpr ⟨(hA r hr).2, Finset.mem_range.mpr ?_⟩
    apply (Nat.div_lt_iff_lt_mul he).mpr
    rw [hmul]
    exact (hA r hr).1
  have htri : (∑ j ∈ Finset.range m, (j : ℝ)) * 2 = (m : ℝ) * ((m : ℝ) - 1) := by
    have hsub' : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ m from hm), Nat.cast_one]
    rw [← Nat.cast_sum, ← hsub']
    exact_mod_cast Finset.sum_range_id_mul_two m
  have hsum : ∑ j ∈ Finset.range m, (1 - (j : ℝ) / m) = ((m : ℝ) + 1) / 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp [hm'.ne']
    nlinarith only [htri]
  calc
    _ ≤ ∑ p ∈ A, g (F p) := by
      apply Finset.sum_le_sum
      intro p _
      have hpe : ((p / e : ℕ) : ℝ) * (e : ℝ) ≤ p := by
        exact_mod_cast Nat.div_mul_le_self p e
      change 1 - (p : ℝ) / x ≤ 1 - ((p / e : ℕ) : ℝ) / m
      have hfrac : ((p / e : ℕ) : ℝ) / m ≤ (p : ℝ) / x := by
        rw [← hmul', div_le_div_iff₀ hm' (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_left hpe hm'.le]
      linarith only [hfrac]
    _ = ∑ p ∈ A.image F, g p := (Finset.sum_image hinj).symm
    _ ≤ ∑ p ∈ B ×ˢ Finset.range m, g p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      have hp' : (p.2 : ℝ) ≤ m :=
        Nat.cast_le.mpr (Finset.mem_range.mp (Finset.mem_product.mp hp).2).le
      exact sub_nonneg.mpr ((div_le_one hm').mpr hp')
    _ = (B.card : ℝ) * ((x : ℝ) / (2 * e) + 1 / 2) := by
      rw [Finset.sum_product]
      simp only [g, hsum, Finset.sum_const, nsmul_eq_mul]
      have he' : (0 : ℝ) < e := Nat.cast_pos.mpr he
      rw [← hmul']
      field_simp [he'.ne']

/-- The residue classes of last-window offsets are the reflected coarse labels of the row. -/
theorem lastWindowOffsetWeight_le {S : AddSubmonoid ℕ} {x e E : ℕ}
    (hx : 0 < x) (he : 0 < e) (hex : e ∣ x) :
    let B := (rowResidues S x E).image (ZMod.cast : ZMod x → ZMod e)
    (∑ p ∈ lastWindowOffsets S x E, (1 - (p : ℝ) / x)) ≤
      (B.card : ℝ) * ((x : ℝ) / (2 * e) + 1 / 2) := by
  classical
  intro B
  let C := B.image (fun r => (E : ZMod e) - r)
  have hA (p : ℕ) (hp : p ∈ lastWindowOffsets S x E) : p < x ∧ (p : ZMod e) ∈ C := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hzW, hzS⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzE, hzx⟩ := Shared.mem_lastWindow.mp hzW
    refine ⟨by omega, ?_⟩
    rw [Nat.cast_sub hzE]
    apply Finset.mem_image_of_mem
    have hzB := Finset.mem_image_of_mem (ZMod.cast : ZMod x → ZMod e)
      (natCast_mem_rowResidues (x := x) hzS hzE)
    rwa [ZMod.cast_natCast hex z] at hzB
  refine (offsetWeight_le_of_residueCover he hx hex _ C hA).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_image_le (s := B)))
    (by positivity)

/-- A coarse top projection of rank at most `3e/11` leaves a rounding fee at most
`3x/(22n) + e/(2n)` at the finite cutoff. -/
theorem phaseDensity_le_of_coarseTopRank {S : AddSubmonoid ℕ} {n x e : ℕ} {s : ℝ}
    (hn : 0 < n) (hx : x ∈ S) (hx₀ : 0 < x) (hs : 0 ≤ s) (he : 0 < e) (hex : e ∣ x)
    (hrank : 11 * ((rowResidues S x ⌊s * n⌋₊).image (ZMod.cast : ZMod x → ZMod e)).card ≤
      3 * e) :
    prefixDensity S n s ≤ (∫ t in 0..s, phaseDensity S n x t) +
      (3 * (x : ℝ) / 22 + (e : ℝ) / 2) / n := by
  let E := ⌊s * n⌋₊
  let t := (E : ℝ) / n
  let A := lastWindowOffsets S x E
  let B := (rowResidues S x E).image (ZMod.cast : ZMod x → ZMod e)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he' : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have ht : t ≤ s := (div_le_iff₀ hn').mpr (Nat.floor_le (by positivity))
  have hcut : ⌊t * n⌋₊ = E := by
    rw [show t * n = (E : ℝ) from div_mul_cancel₀ _ hn'.ne', Nat.floor_natCast]
  have hF : prefixDensity S n t = prefixDensity S n s := by simp only [prefixDensity, hcut, E]
  have hI : (∫ u in 0..t, phaseDensity S n x u) ≤ ∫ u in 0..s, phaseDensity S n x u := by
    have hm := phaseDensity_monotone S n x
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := 0) (b := t) (c := s) hm.intervalIntegrable hm.intervalIntegrable
    have hp : 0 ≤ ∫ u in t..s, phaseDensity S n x u :=
      intervalIntegral.integral_nonneg ht fun u _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith only [hadd, hp]
  have hcost : (B.card : ℝ) * ((x : ℝ) / (2 * e) + 1 / 2) ≤ 3 * (x : ℝ) / 22 + (e : ℝ) / 2 := by
    have hcast : 11 * (B.card : ℝ) ≤ 3 * (e : ℝ) := by exact_mod_cast hrank
    have hle : (B.card : ℝ) ≤ 3 * e / 11 := (le_div_iff₀ (by norm_num)).mpr (by linarith)
    refine (mul_le_mul_of_nonneg_right hle (by positivity)).trans ?_
    have hmain : (3 * (e : ℝ) / 11) * ((x : ℝ) / (2 * e) + 1 / 2) =
        3 * (x : ℝ) / 22 + 3 * (e : ℝ) / 22 := by
      field_simp [he'.ne']
      ring
    rw [hmain]
    linarith only [he']
  have hm := phaseDensity_offset_moment (E := E) hn hx hx₀
  change (n : ℝ) * (prefixDensity S n t - ∫ u in 0..t, phaseDensity S n x u) =
    (A.card : ℝ) - (∑ p ∈ A, (p : ℝ)) / (x : ℝ) - 1 at hm
  have hweights := (lastWindowOffsetWeight_le (S := S) (E := E) hx₀ he hex).trans hcost
  change (∑ p ∈ A, (1 - (p : ℝ) / x)) ≤ _ at hweights
  rw [Finset.sum_sub_distrib, ← Finset.sum_div] at hweights
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hweights
  have hscaled : prefixDensity S n t - (∫ u in 0..t, phaseDensity S n x u) ≤
      (3 * (x : ℝ) / 22 + (e : ℝ) / 2) / n := by
    apply (le_div_iff₀ hn').mpr
    linarith only [hm, hweights]
  linarith only [hF, hI, hscaled]

end Erdos361.Row19
