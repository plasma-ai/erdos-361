module

public import Erdos361.Certificates.LowBandsResidual.Band5TinyWord27

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual.Through27Tiny

open BandsScalar BandsCoupled

private theorem fixedDensity5 : density true 5 = (11 / 52) := by
  change min (max (real (⟨1, 3⟩ : NQ)/2) (real (⟨7, 31⟩ : NQ))) (real (⟨11, 51⟩ : NQ)) = _
  norm_num [real, NQ.val, NQ.den]

private theorem fixedDensity6 : density true 6 = (2 / 11) := by
  change min (max (real (⟨2, 8⟩ : NQ)/2) (real (⟨2, 10⟩ : NQ))) (real (⟨11, 51⟩ : NQ)) = _
  norm_num [real, NQ.val, NQ.den]

private theorem fixedDensity7 : density true 7 = (6 / 37) := by
  change min (max (real (⟨2, 8⟩ : NQ)/2) (real (⟨6, 36⟩ : NQ))) (real (⟨11, 51⟩ : NQ)) = _
  norm_num [real, NQ.val, NQ.den]

private theorem fixedDensity9 : density true 9 = (4 / 29) := by
  change min (max (real (⟨2, 10⟩ : NQ)/2) (real (⟨4, 28⟩ : NQ))) (real (⟨11, 51⟩ : NQ)) = _
  norm_num [real, NQ.val, NQ.den]

private theorem fixedDensity10 : density true 10 = (4 / 33) := by
  change min (max (real (⟨2, 12⟩ : NQ)/2) (real (⟨4, 32⟩ : NQ))) (real (⟨11, 51⟩ : NQ)) = _
  norm_num [real, NQ.val, NQ.den]

private theorem fixedDensity11 : density true 11 = (1 / 9) := by
  change min (max (real (⟨2, 12⟩ : NQ)/2) (real (⟨1, 8⟩ : NQ))) (real (⟨11, 51⟩ : NQ)) = _
  norm_num [real, NQ.val, NQ.den]

private theorem fixedDensity12 : density true 12 = (3 / 29) := by
  change min (max (real (⟨1, 7⟩ : NQ)/2) (real (⟨3, 28⟩ : NQ))) (real (⟨11, 51⟩ : NQ)) = _
  norm_num [real, NQ.val, NQ.den]

private theorem fixedDensity13 : density true 13 = (3 / 29) := by
  change min (max (real (⟨1, 7⟩ : NQ)/2) (real (⟨3, 28⟩ : NQ))) (real (⟨11, 51⟩ : NQ)) = _
  norm_num [real, NQ.val, NQ.den]

private theorem fixedCheck0 : wordOK true ⟨0,1,4,2,356606606608⟩ 211538461539 162162162163 = true := by decide +kernel

theorem fixedWord0
    {a : ℝ} {mass : ℕ → ℝ} {F : ℝ → ℝ} (ha : 0 < a) (hsmall : a ≤ 1/672)
    (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 5 a residualSmall5Through27 residualLarge5Through27 (real (band5TopCap true))
      (real (band5StripCap true)) mass) (hmix : ScalarMixedRows 5 420 28 a mass)
    (hF : ∀ e, 0 < e → e ≤ 1/672 → ∀ z ∈ Set.Ioc (0:ℝ) T, density true (scalarArity e z) ≤ F z) :
    ((1 / 84)-a)*(513888888847 / 30062500000000) ≤ chunk (deficit a F mass) a (5 / 28) (1 / 84) +
      chunk (deficit a F mass) a (95 / 672) (1 / 84) := by
  have h := word_gain ha hsmall hnn hm hmix hF (hi := (5 / 28)) (lo := (95 / 672)) (w := (1 / 84))
    fixedCheck0 (by decide) (by decide) fixedDensity5 fixedDensity5 fixedDensity7 fixedDensity7
    (by norm_num [grid]) (by norm_num [grid]) (by norm_num) (by rw [top_eq]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [grid])
  norm_num [grid] at h ⊢
  exact h

private theorem fixedCheck1 : wordOK true ⟨0,1,2,4,382352941178⟩ 211538461539 181818181819 = true := by decide +kernel

theorem fixedWord1
    {a : ℝ} {mass : ℕ → ℝ} {F : ℝ → ℝ} (ha : 0 < a) (hsmall : a ≤ 1/672)
    (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 5 a residualSmall5Through27 residualLarge5Through27 (real (band5TopCap true))
      (real (band5StripCap true)) mass) (hmix : ScalarMixedRows 5 420 28 a mass)
    (hF : ∀ e, 0 < e → e ≤ 1/672 → ∀ z ∈ Set.Ioc (0:ℝ) T, density true (scalarArity e z) ≤ F z) :
    ((1 / 84)-a)*(786764705773 / 71500000000000) ≤ chunk (deficit a F mass) a (4 / 21) (1 / 84) +
      chunk (deficit a F mass) a (13 / 84) (1 / 84) := by
  have h := word_gain ha hsmall hnn hm hmix hF (hi := (4 / 21)) (lo := (13 / 84)) (w := (1 / 84))
    fixedCheck1 (by decide) (by decide) fixedDensity5 fixedDensity5 fixedDensity6 fixedDensity6
    (by norm_num [grid]) (by norm_num [grid]) (by norm_num) (by rw [top_eq]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [grid])
  norm_num [grid] at h ⊢
  exact h

private theorem fixedCheck2 : wordOK true ⟨0,1,2,6,313397129188⟩ 181818181819 137931034483 = true := by decide +kernel

theorem fixedWord2
    {a : ℝ} {mass : ℕ → ℝ} {F : ℝ → ℝ} (ha : 0 < a) (hsmall : a ≤ 1/672)
    (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 5 a residualSmall5Through27 residualLarge5Through27 (real (band5TopCap true))
      (real (band5StripCap true)) mass) (hmix : ScalarMixedRows 5 420 28 a mass)
    (hF : ∀ e, 0 < e → e ≤ 1/672 → ∀ z ∈ Set.Ioc (0:ℝ) T, density true (scalarArity e z) ≤ F z) :
    ((1 / 112)-a)*(506578947257 / 79750000000000) ≤ chunk (deficit a F mass) a (1 / 6) (1 / 112) +
      chunk (deficit a F mass) a (37 / 336) (1 / 112) := by
  have h := word_gain ha hsmall hnn hm hmix hF (hi := (1 / 6)) (lo := (37 / 336)) (w := (1 / 112))
    fixedCheck2 (by decide) (by decide) fixedDensity6 fixedDensity6 fixedDensity9 fixedDensity9
    (by norm_num [grid]) (by norm_num [grid]) (by norm_num) (by rw [top_eq]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [grid])
  norm_num [grid] at h ⊢
  exact h

private theorem fixedCheck3 : wordOK true ⟨0,1,5,4,258169934642⟩ 162162162163 111111111112 = true := by decide +kernel

theorem fixedWord3
    {a : ℝ} {mass : ℕ → ℝ} {F : ℝ → ℝ} (ha : 0 < a) (hsmall : a ≤ 1/672)
    (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 5 a residualSmall5Through27 residualLarge5Through27 (real (band5TopCap true))
      (real (band5StripCap true)) mass) (hmix : ScalarMixedRows 5 420 28 a mass)
    (hF : ∀ e, 0 < e → e ≤ 1/672 → ∀ z ∈ Set.Ioc (0:ℝ) T, density true (scalarArity e z) ≤ F z) :
    ((1 / 224)-a)*(2514705882107 / 166500000000000) ≤ chunk (deficit a F mass) a (29 / 224) (1 / 224) +
      chunk (deficit a F mass) a (59 / 672) (1 / 224) := by
  have h := word_gain ha hsmall hnn hm hmix hF (hi := (29 / 224)) (lo := (59 / 672)) (w := (1 / 224))
    fixedCheck3 (by decide) (by decide) fixedDensity7 fixedDensity7 fixedDensity11 fixedDensity11
    (by norm_num [grid]) (by norm_num [grid]) (by norm_num) (by rw [top_eq]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [grid])
  norm_num [grid] at h ⊢
  exact h

private theorem fixedCheck4 : wordOK true ⟨0,1,6,5,218773096823⟩ 121212121213 103448275863 = true := by decide +kernel

theorem fixedWord4
    {a : ℝ} {mass : ℕ → ℝ} {F : ℝ → ℝ} (ha : 0 < a) (hsmall : a ≤ 1/672)
    (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 5 a residualSmall5Through27 residualLarge5Through27 (real (band5TopCap true))
      (real (band5StripCap true)) mass) (hmix : ScalarMixedRows 5 420 28 a mass)
    (hF : ∀ e, 0 < e → e ≤ 1/672 → ∀ z ∈ Set.Ioc (0:ℝ) T, density true (scalarArity e z) ≤ F z) :
    ((5 / 672)-a)*(5634146340389 / 957000000000000) ≤ chunk (deficit a F mass) a (67 / 672) (5 / 672) +
      chunk (deficit a F mass) a (9 / 112) (5 / 672) := by
  have h := word_gain ha hsmall hnn hm hmix hF (hi := (67 / 672)) (lo := (9 / 112)) (w := (5 / 672))
    fixedCheck4 (by decide) (by decide) fixedDensity10 fixedDensity10 fixedDensity12 fixedDensity13
    (by norm_num [grid]) (by norm_num [grid]) (by norm_num) (by rw [top_eq]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [grid])
  norm_num [grid] at h ⊢
  exact h

private theorem divergingDensity6 : density false 6 = (2 / 11) := by
  change min (max (real (⟨2, 8⟩ : NQ)/2) (real (⟨2, 10⟩ : NQ))) (real (⟨1, 4⟩ : NQ)) = _
  norm_num [real, NQ.val, NQ.den]

private theorem divergingDensity7 : density false 7 = (6 / 37) := by
  change min (max (real (⟨2, 8⟩ : NQ)/2) (real (⟨6, 36⟩ : NQ))) (real (⟨1, 4⟩ : NQ)) = _
  norm_num [real, NQ.val, NQ.den]

private theorem divergingCheck0 : wordOK false ⟨0,1,4,3,324324324326⟩ 181818181819 162162162163 = true := by decide +kernel

theorem divergingWord0
    {a : ℝ} {mass : ℕ → ℝ} {F : ℝ → ℝ} (ha : 0 < a) (hsmall : a ≤ 1/672)
    (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 5 a residualSmall5Through27 residualLarge5Through27 (real (band5TopCap false))
      (real (band5StripCap false)) mass) (hmix : ScalarMixedRows 5 420 28 a mass)
    (hF : ∀ e, 0 < e → e ≤ 1/672 → ∀ z ∈ Set.Ioc (0:ℝ) T, density false (scalarArity e z) ≤ F z) :
    ((5 / 672)-a)*(3999999999659 / 203500000000000) ≤ chunk (deficit a F mass) a (101 / 672) (5 / 672) +
      chunk (deficit a F mass) a (89 / 672) (5 / 672) := by
  have h := word_gain ha hsmall hnn hm hmix hF (hi := (101 / 672)) (lo := (89 / 672)) (w := (5 / 672))
    divergingCheck0 (by decide) (by decide) divergingDensity6 divergingDensity6 divergingDensity7 divergingDensity7
    (by norm_num [grid]) (by norm_num [grid]) (by norm_num) (by rw [top_eq]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [grid])
  norm_num [grid] at h ⊢
  exact h

end Erdos361.Certificates.LowBandsResidual.Through27Tiny
