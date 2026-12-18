module

public import Erdos361.UpperBound.Rows.Row22.StepThreePacking
import Erdos361.UpperBound.Rows.Row22.StepThreeCells.Batch00
import Erdos361.UpperBound.Rows.Row22.StepThreeCells.Batch01
import Erdos361.UpperBound.Rows.Row22.StepThreeCells.Batch02
import Erdos361.UpperBound.Rows.Row22.StepThreeCells.Batch03
import Erdos361.UpperBound.Rows.Row22.StepThreeCells.Batch04
import Erdos361.UpperBound.Rows.Row22.StepThreeCells.Batch05
import Erdos361.UpperBound.Rows.Row22.StepThreeCells.Batch06
import Erdos361.UpperBound.Rows.Row22.StepThreeCells.Batch07
import Erdos361.UpperBound.Rows.Row22.StepThreeCells.Batch08
import Erdos361.UpperBound.Rows.Row22.StepThreeCells.Batch09

/-! # Complete subdivision of the step-three donor domain -/

@[expose] public section

open Filter

namespace Erdos361.Row22

/-- The 78 closed boxes exclude every step-three donor in a nonzero residue. -/
theorem stepThree_donor_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ) : False := by
  obtain ⟨hal, hau, hpl, hpu, hwl, hwu⟩ := H.root_bounds
  rcases le_or_gt s (257 / 672) with hl0 | hh0
  · rcases le_or_gt a (61 / 540) with hl1 | hh1
    · rcases le_or_gt p (439 / 30240) with hl2 | hh2
      · rcases le_or_gt w (439 / 10080) with hl3 | hh3
        · rcases le_or_gt s (853 / 2240) with hl4 | hh4
          · rcases le_or_gt a (121 / 1080) with hl5 | hh5
            · exact stepThreeLeaf00 H H.cutoff_lo hl4 hal hl5 hpl hl2 hwl hl3
            · rcases le_or_gt p (263 / 20160) with hl6 | hh6
              · exact stepThreeLeaf01 H H.cutoff_lo hl4 hh5.le hl1 hpl hl6 hwl hl3
              · exact stepThreeLeaf02 H H.cutoff_lo hl4 hh5.le hl1 hh6.le hl2 hwl hl3
          · exact stepThreeLeaf03 H hh4.le hl0 hal hl1 hpl hl2 hwl hl3
        · rcases le_or_gt s (853 / 2240) with hl7 | hh7
          · rcases le_or_gt a (121 / 1080) with hl8 | hh8
            · exact stepThreeLeaf04 H H.cutoff_lo hl7 hal hl8 hpl hl2 hh3.le hwu
            · rcases le_or_gt p (263 / 20160) with hl9 | hh9
              · exact stepThreeLeaf05 H H.cutoff_lo hl7 hh8.le hl1 hpl hl9 hh3.le hwu
              · exact stepThreeLeaf06 H H.cutoff_lo hl7 hh8.le hl1 hh9.le hl2 hh3.le hwu
          · rcases le_or_gt a (121 / 1080) with hl10 | hh10
            · exact stepThreeLeaf07 H hh7.le hl0 hal hl10 hpl hl2 hh3.le hwu
            · exact stepThreeLeaf08 H hh7.le hl0 hh10.le hl1 hpl hl2 hh3.le hwu
      · exact stepThreeLeaf09 H H.cutoff_lo hl0 hal hl1 hh2.le hpu hwl hwu
    · rcases le_or_gt p (439 / 30240) with hl11 | hh11
      · rcases le_or_gt w (439 / 10080) with hl12 | hh12
        · rcases le_or_gt s (853 / 2240) with hl13 | hh13
          · rcases le_or_gt a (41 / 360) with hl14 | hh14
            · rcases le_or_gt p (263 / 20160) with hl15 | hh15
              · rcases le_or_gt w (263 / 6720) with hl16 | hh16
                · rcases le_or_gt s (5107 / 13440) with hl17 | hh17
                  · rcases le_or_gt a (49 / 432) with hl18 | hh18
                    · exact stepThreeLeaf10 H H.cutoff_lo hl17 hh1.le hl18 hpl hl15 hwl hl16
                    · rcases le_or_gt p (1489 / 120960) with hl19 | hh19
                      · exact stepThreeLeaf11 H H.cutoff_lo hl17 hh18.le hl14 hpl hl19 hwl hl16
                      · rcases le_or_gt w (1489 / 40320) with hl20 | hh20
                        · exact stepThreeLeaf12 H H.cutoff_lo hl17 hh18.le hl14 hh19.le hl15 hwl hl20
                        · rcases le_or_gt s (3401 / 8960) with hl21 | hh21
                          · exact stepThreeLeaf13 H H.cutoff_lo hl21 hh18.le hl14 hh19.le hl15 hh20.le hl16
                          · exact stepThreeLeaf14 H hh21.le hl17 hh18.le hl14 hh19.le hl15 hh20.le hl16
                  · exact stepThreeLeaf15 H hh17.le hl13 hh1.le hl14 hpl hl15 hwl hl16
                · rcases le_or_gt s (5107 / 13440) with hl22 | hh22
                  · rcases le_or_gt a (49 / 432) with hl23 | hh23
                    · exact stepThreeLeaf16 H H.cutoff_lo hl22 hh1.le hl23 hpl hl15 hh16.le hl12
                    · rcases le_or_gt p (1489 / 120960) with hl24 | hh24
                      · exact stepThreeLeaf17 H H.cutoff_lo hl22 hh23.le hl14 hpl hl24 hh16.le hl12
                      · exact stepThreeLeaf18 H H.cutoff_lo hl22 hh23.le hl14 hh24.le hl15 hh16.le hl12
                  · exact stepThreeLeaf19 H hh22.le hl13 hh1.le hl14 hpl hl15 hh16.le hl12
              · rcases le_or_gt w (263 / 6720) with hl25 | hh25
                · exact stepThreeLeaf20 H H.cutoff_lo hl13 hh1.le hl14 hh15.le hl11 hwl hl25
                · rcases le_or_gt s (5107 / 13440) with hl26 | hh26
                  · exact stepThreeLeaf21 H H.cutoff_lo hl26 hh1.le hl14 hh15.le hl11 hh25.le hl12
                  · exact stepThreeLeaf22 H hh26.le hl13 hh1.le hl14 hh15.le hl11 hh25.le hl12
            · rcases le_or_gt p (263 / 20160) with hl27 | hh27
              · rcases le_or_gt w (263 / 6720) with hl28 | hh28
                · rcases le_or_gt s (5107 / 13440) with hl29 | hh29
                  · rcases le_or_gt a (247 / 2160) with hl30 | hh30
                    · rcases le_or_gt p (1489 / 120960) with hl31 | hh31
                      · exact stepThreeLeaf23 H H.cutoff_lo hl29 hh14.le hl30 hpl hl31 hwl hl28
                      · exact stepThreeLeaf24 H H.cutoff_lo hl29 hh14.le hl30 hh31.le hl27 hwl hl28
                    · rcases le_or_gt p (1489 / 120960) with hl32 | hh32
                      · rcases le_or_gt w (1489 / 40320) with hl33 | hh33
                        · rcases le_or_gt s (3401 / 8960) with hl34 | hh34
                          · rcases le_or_gt a (11 / 96) with hl35 | hh35
                            · exact stepThreeLeaf25 H H.cutoff_lo hl34 hh30.le hl35 hpl hl32 hwl hl33
                            · exact stepThreeLeaf26 H H.cutoff_lo hl34 hh35.le hau hpl hl32 hwl hl33
                          · exact stepThreeLeaf27 H hh34.le hl29 hh30.le hau hpl hl32 hwl hl33
                        · rcases le_or_gt s (3401 / 8960) with hl36 | hh36
                          · exact stepThreeLeaf28 H H.cutoff_lo hl36 hh30.le hau hpl hl32 hh33.le hl28
                          · exact stepThreeLeaf29 H hh36.le hl29 hh30.le hau hpl hl32 hh33.le hl28
                      · exact stepThreeLeaf30 H H.cutoff_lo hl29 hh30.le hau hh32.le hl27 hwl hl28
                  · rcases le_or_gt a (247 / 2160) with hl37 | hh37
                    · rcases le_or_gt p (1489 / 120960) with hl38 | hh38
                      · exact stepThreeLeaf31 H hh29.le hl13 hh14.le hl37 hpl hl38 hwl hl28
                      · rcases le_or_gt w (1489 / 40320) with hl39 | hh39
                        · exact stepThreeLeaf32 H hh29.le hl13 hh14.le hl37 hh38.le hl27 hwl hl39
                        · rcases le_or_gt s (2045 / 5376) with hl40 | hh40
                          · exact stepThreeLeaf33 H hh29.le hl40 hh14.le hl37 hh38.le hl27 hh39.le hl28
                          · exact stepThreeLeaf34 H hh40.le hl13 hh14.le hl37 hh38.le hl27 hh39.le hl28
                    · rcases le_or_gt p (1489 / 120960) with hl41 | hh41
                      · exact stepThreeLeaf35 H hh29.le hl13 hh37.le hau hpl hl41 hwl hl28
                      · exact stepThreeLeaf36 H hh29.le hl13 hh37.le hau hh41.le hl27 hwl hl28
                · rcases le_or_gt s (5107 / 13440) with hl42 | hh42
                  · exact stepThreeLeaf37 H H.cutoff_lo hl42 hh14.le hau hpl hl27 hh28.le hl12
                  · rcases le_or_gt a (247 / 2160) with hl43 | hh43
                    · rcases le_or_gt p (1489 / 120960) with hl44 | hh44
                      · exact stepThreeLeaf38 H hh42.le hl13 hh14.le hl43 hpl hl44 hh28.le hl12
                      · exact stepThreeLeaf39 H hh42.le hl13 hh14.le hl43 hh44.le hl27 hh28.le hl12
                    · exact stepThreeLeaf40 H hh42.le hl13 hh43.le hau hpl hl27 hh28.le hl12
              · rcases le_or_gt w (263 / 6720) with hl45 | hh45
                · rcases le_or_gt s (5107 / 13440) with hl46 | hh46
                  · exact stepThreeLeaf41 H H.cutoff_lo hl46 hh14.le hau hh27.le hl11 hwl hl45
                  · exact stepThreeLeaf42 H hh46.le hl13 hh14.le hau hh27.le hl11 hwl hl45
                · rcases le_or_gt s (5107 / 13440) with hl47 | hh47
                  · exact stepThreeLeaf43 H H.cutoff_lo hl47 hh14.le hau hh27.le hl11 hh45.le hl12
                  · exact stepThreeLeaf44 H hh47.le hl13 hh14.le hau hh27.le hl11 hh45.le hl12
          · rcases le_or_gt a (41 / 360) with hl48 | hh48
            · rcases le_or_gt p (263 / 20160) with hl49 | hh49
              · exact stepThreeLeaf45 H hh13.le hl0 hh1.le hl48 hpl hl49 hwl hl12
              · rcases le_or_gt w (263 / 6720) with hl50 | hh50
                · exact stepThreeLeaf46 H hh13.le hl0 hh1.le hl48 hh49.le hl11 hwl hl50
                · rcases le_or_gt s (5129 / 13440) with hl51 | hh51
                  · exact stepThreeLeaf47 H hh13.le hl51 hh1.le hl48 hh49.le hl11 hh50.le hl12
                  · exact stepThreeLeaf48 H hh51.le hl0 hh1.le hl48 hh49.le hl11 hh50.le hl12
            · rcases le_or_gt p (263 / 20160) with hl52 | hh52
              · rcases le_or_gt w (263 / 6720) with hl53 | hh53
                · rcases le_or_gt s (5129 / 13440) with hl54 | hh54
                  · rcases le_or_gt a (247 / 2160) with hl55 | hh55
                    · exact stepThreeLeaf49 H hh13.le hl54 hh48.le hl55 hpl hl52 hwl hl53
                    · exact stepThreeLeaf50 H hh13.le hl54 hh55.le hau hpl hl52 hwl hl53
                  · exact stepThreeLeaf51 H hh54.le hl0 hh48.le hau hpl hl52 hwl hl53
                · rcases le_or_gt s (5129 / 13440) with hl56 | hh56
                  · rcases le_or_gt a (247 / 2160) with hl57 | hh57
                    · exact stepThreeLeaf52 H hh13.le hl56 hh48.le hl57 hpl hl52 hh53.le hl12
                    · exact stepThreeLeaf53 H hh13.le hl56 hh57.le hau hpl hl52 hh53.le hl12
                  · exact stepThreeLeaf54 H hh56.le hl0 hh48.le hau hpl hl52 hh53.le hl12
              · rcases le_or_gt w (263 / 6720) with hl58 | hh58
                · exact stepThreeLeaf55 H hh13.le hl0 hh48.le hau hh52.le hl11 hwl hl58
                · rcases le_or_gt s (5129 / 13440) with hl59 | hh59
                  · exact stepThreeLeaf56 H hh13.le hl59 hh48.le hau hh52.le hl11 hh58.le hl12
                  · exact stepThreeLeaf57 H hh59.le hl0 hh48.le hau hh52.le hl11 hh58.le hl12
        · rcases le_or_gt s (853 / 2240) with hl60 | hh60
          · exact stepThreeLeaf58 H H.cutoff_lo hl60 hh1.le hau hpl hl11 hh12.le hwu
          · rcases le_or_gt a (41 / 360) with hl61 | hh61
            · exact stepThreeLeaf59 H hh60.le hl0 hh1.le hl61 hpl hl11 hh12.le hwu
            · exact stepThreeLeaf60 H hh60.le hl0 hh61.le hau hpl hl11 hh12.le hwu
      · rcases le_or_gt w (439 / 10080) with hl62 | hh62
        · rcases le_or_gt s (853 / 2240) with hl63 | hh63
          · exact stepThreeLeaf61 H H.cutoff_lo hl63 hh1.le hau hh11.le hpu hwl hl62
          · exact stepThreeLeaf62 H hh63.le hl0 hh1.le hau hh11.le hpu hwl hl62
        · rcases le_or_gt s (853 / 2240) with hl64 | hh64
          · exact stepThreeLeaf63 H H.cutoff_lo hl64 hh1.le hau hh11.le hpu hh62.le hwu
          · exact stepThreeLeaf64 H hh64.le hl0 hh1.le hau hh11.le hpu hh62.le hwu
  · rcases le_or_gt a (61 / 540) with hl65 | hh65
    · rcases le_or_gt p (439 / 30240) with hl66 | hh66
      · rcases le_or_gt w (439 / 10080) with hl67 | hh67
        · exact stepThreeLeaf65 H hh0.le H.cutoff_hi hal hl65 hpl hl66 hwl hl67
        · rcases le_or_gt s (2581 / 6720) with hl68 | hh68
          · exact stepThreeLeaf66 H hh0.le hl68 hal hl65 hpl hl66 hh67.le hwu
          · exact stepThreeLeaf67 H hh68.le H.cutoff_hi hal hl65 hpl hl66 hh67.le hwu
      · exact stepThreeLeaf68 H hh0.le H.cutoff_hi hal hl65 hh66.le hpu hwl hwu
    · rcases le_or_gt p (439 / 30240) with hl69 | hh69
      · rcases le_or_gt w (439 / 10080) with hl70 | hh70
        · rcases le_or_gt s (2581 / 6720) with hl71 | hh71
          · rcases le_or_gt a (41 / 360) with hl72 | hh72
            · exact stepThreeLeaf69 H hh0.le hl71 hh65.le hl72 hpl hl69 hwl hl70
            · rcases le_or_gt p (263 / 20160) with hl73 | hh73
              · exact stepThreeLeaf70 H hh0.le hl71 hh72.le hau hpl hl73 hwl hl70
              · exact stepThreeLeaf71 H hh0.le hl71 hh72.le hau hh73.le hl69 hwl hl70
          · exact stepThreeLeaf72 H hh71.le H.cutoff_hi hh65.le hau hpl hl69 hwl hl70
        · rcases le_or_gt s (2581 / 6720) with hl74 | hh74
          · rcases le_or_gt a (41 / 360) with hl75 | hh75
            · exact stepThreeLeaf73 H hh0.le hl74 hh65.le hl75 hpl hl69 hh70.le hwu
            · exact stepThreeLeaf74 H hh0.le hl74 hh75.le hau hpl hl69 hh70.le hwu
          · rcases le_or_gt a (41 / 360) with hl76 | hh76
            · exact stepThreeLeaf75 H hh74.le H.cutoff_hi hh65.le hl76 hpl hl69 hh70.le hwu
            · exact stepThreeLeaf76 H hh74.le H.cutoff_hi hh76.le hau hpl hl69 hh70.le hwu
      · exact stepThreeLeaf77 H hh0.le H.cutoff_hi hh65.le hau hh69.le hpu hwl hwu

end Erdos361.Row22
