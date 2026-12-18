module

public import Erdos361.Certificates.LowBandsResidual.Band5TinyDeficits27
import all Erdos361.Certificates.LowBandsResidual.Band5TinyCover27
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A uniform gap in the initial staircase at the band-five join -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates Certificates.BandsScalar Certificates.LowBandsResidual
open Certificates.LowBandsResidual.Through27Tiny

/-- Five disjoint sample pairs bound the staircase error for a fixed top order. -/
private theorem fixed_deficits_le
    {a : ℝ} {mass : ℕ → ℝ} {F : ℝ → ℝ} (ha : 0 < a) (hsmall : a ≤ 1 / 672)
    (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 5 a residualSmall5Through27 residualLarge5Through27
      (real (band5TopCap true)) (real (band5StripCap true)) mass)
    (hmix : ScalarMixedRows 5 420 28 a mass)
    (hF : ∀ e, 0 < e → e ≤ 1 / 672 → ∀ z ∈ Set.Ioc (0 : ℝ) T,
      density true (scalarArity e z) ≤ F z) :
    real (band5Through27TinyBranch true).integral +
      a * real (band5Through27TinyBranch true).variation -
      pref (deficit a F mass) ⌊T / a⌋₊ ≤ 238095 / 10000000 := by
  let D := deficit a F mass
  have hD (i : ℕ) : 0 ≤ D i := le_max_left _ _
  have H0 := fixedWord0 ha hsmall hnn hm hmix hF
  change _ ≤ chunk D _ _ _ + chunk D _ _ _ at H0
  unfold chunk at H0
  have H1 := fixedWord1 ha hsmall hnn hm hmix hF
  change _ ≤ chunk D _ _ _ + chunk D _ _ _ at H1
  unfold chunk at H1
  have H2 := fixedWord2 ha hsmall hnn hm hmix hF
  change _ ≤ chunk D _ _ _ + chunk D _ _ _ at H2
  unfold chunk at H2
  have H3 := fixedWord3 ha hsmall hnn hm hmix hF
  change _ ≤ chunk D _ _ _ + chunk D _ _ _ at H3
  unfold chunk at H3
  have H4 := fixedWord4 ha hsmall hnn hm hmix hF
  change _ ≤ chunk D _ _ _ + chunk D _ _ _ at H4
  unfold chunk at H4
  have start0 : 0 ≤ pref D (first a (4 / 21)) := Finset.sum_nonneg fun i _ => hD i
  have G0 := gap (hi := (4 / 21)) (w := (1 / 84)) (top₂ := (5 / 28)) hD ha
    (by rw [top_eq]) (by norm_num) (by norm_num)
  have G1 := gap (hi := (5 / 28)) (w := (1 / 84)) (top₂ := (1 / 6)) hD ha
    (by rw [top_eq]; norm_num) (by norm_num) (by norm_num)
  have G2 := gap (hi := (1 / 6)) (w := (1 / 112)) (top₂ := (13 / 84)) hD ha
    (by rw [top_eq]; norm_num) (by norm_num) (by norm_num)
  have G3 := gap (hi := (13 / 84)) (w := (1 / 84)) (top₂ := (95 / 672)) hD ha
    (by rw [top_eq]; norm_num) (by norm_num) (by norm_num)
  have G4 := gap (hi := (95 / 672)) (w := (1 / 84)) (top₂ := (29 / 224)) hD ha
    (by rw [top_eq]; norm_num) (by norm_num) (by norm_num)
  have G5 := gap (hi := (29 / 224)) (w := (1 / 224)) (top₂ := (37 / 336)) hD ha
    (by rw [top_eq]; norm_num) (by norm_num) (by norm_num)
  have G6 := gap (hi := (37 / 336)) (w := (1 / 112)) (top₂ := (67 / 672)) hD ha
    (by rw [top_eq]; norm_num) (by norm_num) (by norm_num)
  have G7 := gap (hi := (67 / 672)) (w := (5 / 672)) (top₂ := (59 / 672)) hD ha
    (by rw [top_eq]; norm_num) (by norm_num) (by norm_num)
  have G8 := gap (hi := (59 / 672)) (w := (1 / 224)) (top₂ := (9 / 112)) hD ha
    (by rw [top_eq]; norm_num) (by norm_num) (by norm_num)
  have EN := sample_end (hi := (9 / 112)) (w := (5 / 672)) ha hsmall
    (by rw [top_eq]; norm_num) (by norm_num) (by norm_num)
  have lastCap := pref_mono hD (show first a (9 / 112) + count a (5 / 672) ≤ ⌊T / a⌋₊ by omega)
  change _ - pref D _ ≤ _
  have hconst : real (band5Through27TinyBranch true).integral =
      826757804352433 / 34471700994931200 ∧
      real (band5Through27TinyBranch true).variation = (31 / 208) := by
    norm_num [real, band5Through27TinyBranch, NQ.val, NQ.den]
  rw [hconst.1, hconst.2]
  linarith only [hsmall, start0, lastCap, H0, H1, H2, H3, H4, G0, G1, G2, G3, G4, G5, G6, G7, G8]

/-- A single pair suffices when the top order diverges. -/
private theorem diverging_deficits_le
    {a : ℝ} {mass : ℕ → ℝ} {F : ℝ → ℝ} (ha : 0 < a) (hsmall : a ≤ 1 / 672)
    (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 5 a residualSmall5Through27 residualLarge5Through27
      (real (band5TopCap false)) (real (band5StripCap false)) mass)
    (hmix : ScalarMixedRows 5 420 28 a mass)
    (hF : ∀ e, 0 < e → e ≤ 1 / 672 → ∀ z ∈ Set.Ioc (0 : ℝ) T,
      density false (scalarArity e z) ≤ F z) :
    real (band5Through27TinyBranch false).integral +
      a * real (band5Through27TinyBranch false).variation -
      pref (deficit a F mass) ⌊T / a⌋₊ ≤ 238095 / 10000000 := by
  let D := deficit a F mass
  have hD (i : ℕ) : 0 ≤ D i := le_max_left _ _
  have H0 := divergingWord0 ha hsmall hnn hm hmix hF
  change _ ≤ chunk D _ _ _ + chunk D _ _ _ at H0
  unfold chunk at H0
  have start0 : 0 ≤ pref D (first a (101 / 672)) := Finset.sum_nonneg fun i _ => hD i
  have G0 := gap (hi := (101 / 672)) (w := (5 / 672)) (top₂ := (89 / 672)) hD ha
    (by rw [top_eq]; norm_num) (by norm_num) (by norm_num)
  have EN := sample_end (hi := (89 / 672)) (w := (5 / 672)) ha hsmall
    (by rw [top_eq]; norm_num) (by norm_num) (by norm_num)
  have lastCap := pref_mono hD (show first a (89 / 672) + count a (5 / 672) ≤ ⌊T / a⌋₊ by omega)
  change _ - pref D _ ≤ _
  have hconst : real (band5Through27TinyBranch false).integral =
      817287556826353 / 34471700994931200 ∧
      real (band5Through27TinyBranch false).variation = (11 / 80) := by
    norm_num [real, band5Through27TinyBranch, NQ.val, NQ.den]
  rw [hconst.1, hconst.2]
  linarith only [hsmall, start0, lastCap, H0, G0]

/-- The gains on disjoint mixed words close the tiny staircase for either top alternative. -/
theorem fifth_profile_residual_tiny (fixed : Bool) {a : ℝ} {mass : ℕ → ℝ}
    (ha : 0 < a) (hsmall : a ≤ 1 / 672) (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 5 a residualSmall5Through27 residualLarge5Through27
      (real (band5TopCap fixed)) (real (band5StripCap fixed)) mass)
    (hmix : ScalarMixedRows 5 420 28 a mass) :
    ∑ i ∈ Finset.range ⌊bandJoin 5 / a⌋₊, mass i ≤ 238095 / 10000000 := by
  classical
  let M := ⌊T / a⌋₊
  have hT : 0 ≤ T := by rw [top_eq]; norm_num
  have hM : (M : ℝ) * a ≤ T := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hT ha.le))
  obtain ⟨bottom, steps, hbot, hsteps, hI, hV, hbound⟩ :=
    stairOK_sound profile5Through27_ok (band5Through27Stair fixed)
  let F := scalarStair bottom steps
  have hstart : real (band5Through27TinyBranch fixed).start = 1 / 672 := by
    norm_num [band5Through27TinyBranch, real, NQ.ofFrac, NQ.val, NQ.den]
  have hF : ∀ e, 0 < e → e ≤ 1 / 672 → ∀ z ∈ Set.Ioc (0 : ℝ) T,
      density fixed (scalarArity e z) ≤ F z :=
    fun e he hhi => hbound e he (hstart ▸ hhi)
  have hrow (i : ℕ) (hi : i < M) : mass i ≤ a * F (height a i) := by
    have hi' : (i : ℝ) < M := by exact_mod_cast hi
    have ht : 0 < height a i := by
      dsimp only [height]
      linarith [mul_lt_mul_of_pos_right hi' ha]
    have ht' : height a i ≤ T := sub_le_self _ (by positivity)
    exact (scalarRowModel_le_density ha (profileOK_sound profile5Through27_ok).2.2 hm hi).trans
      (mul_le_mul_of_nonneg_left (hF _ ha hsmall _ ⟨ht, ht'⟩) ha.le)
  have hsave :
      pref (deficit a F mass) M =
        (∑ i ∈ Finset.range M, a * F (height a i)) - ∑ i ∈ Finset.range M, mass i := by
    unfold pref
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact max_eq_right (sub_nonneg.mpr (hrow i (Finset.mem_range.mp hi)))
  have hstair := sum_scalarStair_le ha hbot hM steps hsteps
  rw [tiny27_variation, ← add_assoc] at hstair
  rw [show profile5Through27.index = 5 from rfl] at hI
  change _ ≤ bandJoin 5 * bottom + (steps.map fun p => (bandJoin 5 - p.1) * p.2).sum +
    a * (steps.map Prod.snd).sum at hstair
  rw [hI, hV] at hstair
  have hcost : real (band5Through27TinyBranch fixed).integral +
      a * real (band5Through27TinyBranch fixed).variation -
      pref (deficit a F mass) M ≤ 238095 / 10000000 := by
    cases fixed
    · exact diverging_deficits_le ha hsmall hnn hm hmix hF
    · exact fixed_deficits_le ha hsmall hnn hm hmix hF
  change ∑ i ∈ Finset.range M, a * F (height a i) ≤ _ at hstair
  rw [hsave] at hcost
  linarith only [hstair, hcost]

end Erdos361.Reciprocal
