module

public import Erdos361.Certificates.LowBandsResidual.Band5TinyCertificates27

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual.Through27Tiny

open BandsScalar BandsCoupled

theorem fixedDeficits
    {a : ℝ} {mass : ℕ → ℝ} {F : ℝ → ℝ} (ha : 0 < a) (hsmall : a ≤ 1/672)
    (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 5 a residualSmall5Through27 residualLarge5Through27 (real (band5TopCap true))
      (real (band5StripCap true)) mass) (hmix : ScalarMixedRows 5 420 28 a mass)
    (hF : ∀ e, 0 < e → e ≤ 1/672 → ∀ z ∈ Set.Ioc (0:ℝ) T, density true (scalarArity e z) ≤ F z) :
    real (band5Through27TinyBranch true).integral + a*real (band5Through27TinyBranch true).variation -
      pref (deficit a F mass) ⌊T/a⌋₊ < bandBaseline 5 := by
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
  have lastCap := pref_mono hD (show first a (9 / 112) + count a (5 / 672) ≤ ⌊T/a⌋₊ by omega)
  change _ - pref D _ < _
  have hconst : real (band5Through27TinyBranch true).integral = (826757804352433 / 34471700994931200) ∧
      real (band5Through27TinyBranch true).variation = (31 / 208) := by
    norm_num [real, band5Through27TinyBranch, NQ.val, NQ.den]
  rw [hconst.1, hconst.2, show bandBaseline 5 = 1/42 by norm_num [bandBaseline]]
  linarith only [hsmall, start0, lastCap, H0, H1, H2, H3, H4, G0, G1, G2, G3, G4, G5, G6, G7, G8]

theorem divergingDeficits
    {a : ℝ} {mass : ℕ → ℝ} {F : ℝ → ℝ} (ha : 0 < a) (hsmall : a ≤ 1/672)
    (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 5 a residualSmall5Through27 residualLarge5Through27 (real (band5TopCap false))
      (real (band5StripCap false)) mass) (hmix : ScalarMixedRows 5 420 28 a mass)
    (hF : ∀ e, 0 < e → e ≤ 1/672 → ∀ z ∈ Set.Ioc (0:ℝ) T, density false (scalarArity e z) ≤ F z) :
    real (band5Through27TinyBranch false).integral + a*real (band5Through27TinyBranch false).variation -
      pref (deficit a F mass) ⌊T/a⌋₊ < bandBaseline 5 := by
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
  have lastCap := pref_mono hD (show first a (89 / 672) + count a (5 / 672) ≤ ⌊T/a⌋₊ by omega)
  change _ - pref D _ < _
  have hconst : real (band5Through27TinyBranch false).integral = (817287556826353 / 34471700994931200) ∧
      real (band5Through27TinyBranch false).variation = (11 / 80) := by
    norm_num [real, band5Through27TinyBranch, NQ.val, NQ.den]
  rw [hconst.1, hconst.2, show bandBaseline 5 = 1/42 by norm_num [bandBaseline]]
  linarith only [hsmall, start0, lastCap, H0, G0]

end Erdos361.Certificates.LowBandsResidual.Through27Tiny
