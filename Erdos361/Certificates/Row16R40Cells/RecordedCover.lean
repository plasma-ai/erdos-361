module

public import Erdos361.Certificates.Row16R40Cells.Recorded
import Erdos361.Certificates.Row16R40Cells.Data00
import Erdos361.Certificates.Row16R40Cells.Data01
import Erdos361.Certificates.Row16R40Cells.Data02
import Erdos361.Certificates.Row16R40Cells.Data03
import Erdos361.Certificates.Row16R40Cells.Data04
import Erdos361.Certificates.Row16R40Cells.Data05
import Erdos361.Certificates.Row16R40Cells.Data06
import Erdos361.Certificates.Row16R40Cells.Data07
import Erdos361.Certificates.Row16R40Cells.Data08
import Erdos361.Certificates.Row16R40Cells.Data09
import Erdos361.Certificates.Row16R40Cells.Data10
import Erdos361.Certificates.Row16R40Cells.Data11
import Erdos361.Certificates.Row16R40Cells.Data12
import Erdos361.Certificates.Row16R40Cells.Data13
import Erdos361.Certificates.Row16R40Cells.Data14
import Erdos361.Certificates.Row16R40Cells.Data15
import Mathlib.Tactic.NormNum

/-! # Coverage of all positive R40 cutoff blocks -/

@[expose] public section

namespace Erdos361.Certificates.Row16R40Cells

private theorem recordedBlock0 : blockRecordedQ (NQ.ofFrac 31 120) (NQ.ofFrac 7 27) = true := by
  decide +kernel

private theorem recordedPrefixes0 : cells0.all (prefixRecordedQ (NQ.ofFrac 7 27)) = true := by
  decide +kernel

private theorem recordedBlock1 : blockRecordedQ (NQ.ofFrac 7 27) (NQ.ofFrac 6 23) = true := by
  decide +kernel

private theorem recordedPrefixes1 : cells1.all (prefixRecordedQ (NQ.ofFrac 6 23)) = true := by
  decide +kernel

private theorem recordedBlock2 : blockRecordedQ (NQ.ofFrac 6 23) (NQ.ofFrac 5 19) = true := by
  decide +kernel

private theorem recordedPrefixes2 : cells2.all (prefixRecordedQ (NQ.ofFrac 5 19)) = true := by
  decide +kernel

private theorem recordedBlock3 : blockRecordedQ (NQ.ofFrac 5 19) (NQ.ofFrac 79 300) = true := by
  decide +kernel

private theorem recordedPrefixes3 : cells3.all (prefixRecordedQ (NQ.ofFrac 79 300)) = true := by
  decide +kernel

private theorem recordedBlock4 : blockRecordedQ (NQ.ofFrac 79 300) (NQ.ofFrac 33 125) = true := by
  decide +kernel

private theorem recordedPrefixes4 : cells4.all (prefixRecordedQ (NQ.ofFrac 33 125)) = true := by
  decide +kernel

private theorem recordedBlock5 : blockRecordedQ (NQ.ofFrac 33 125) (NQ.ofFrac 53 200) = true := by
  decide +kernel

private theorem recordedPrefixes5 : cells5.all (prefixRecordedQ (NQ.ofFrac 53 200)) = true := by
  decide +kernel

private theorem recordedBlock6 : blockRecordedQ (NQ.ofFrac 53 200) (NQ.ofFrac 4 15) = true := by
  decide +kernel

private theorem recordedPrefixes6 : cells6.all (prefixRecordedQ (NQ.ofFrac 4 15)) = true := by
  decide +kernel

private theorem recordedBlock7 : blockRecordedQ (NQ.ofFrac 4 15) (NQ.ofFrac 67 250) = true := by
  decide +kernel

private theorem recordedPrefixes7 : cells7.all (prefixRecordedQ (NQ.ofFrac 67 250)) = true := by
  decide +kernel

private theorem recordedBlock8 : blockRecordedQ (NQ.ofFrac 67 250) (NQ.ofFrac 269 1000) = true := by
  decide +kernel

private theorem recordedPrefixes8 : cells8.all (prefixRecordedQ (NQ.ofFrac 269 1000)) = true := by
  decide +kernel

private theorem recordedBlock9 : blockRecordedQ (NQ.ofFrac 269 1000) (NQ.ofFrac 27 100) = true := by
  decide +kernel

private theorem recordedPrefixes9 : cells9.all (prefixRecordedQ (NQ.ofFrac 27 100)) = true := by
  decide +kernel

private theorem recordedBlock10 : blockRecordedQ (NQ.ofFrac 27 100) (NQ.ofFrac 271 1000) = true := by
  decide +kernel

private theorem recordedPrefixes10 : cells10.all (prefixRecordedQ (NQ.ofFrac 271 1000)) = true := by
  decide +kernel

private theorem recordedBlock11 : blockRecordedQ (NQ.ofFrac 271 1000) (NQ.ofFrac 34 125) = true := by
  decide +kernel

private theorem recordedPrefixes11 : cells11.all (prefixRecordedQ (NQ.ofFrac 34 125)) = true := by
  decide +kernel

private theorem recordedBlock12 : blockRecordedQ (NQ.ofFrac 34 125) (NQ.ofFrac 273 1000) = true := by
  decide +kernel

private theorem recordedPrefixes12 : cells12.all (prefixRecordedQ (NQ.ofFrac 273 1000)) = true := by
  decide +kernel

private theorem recordedBlock13 : blockRecordedQ (NQ.ofFrac 273 1000) (NQ.ofFrac 137 500) = true := by
  decide +kernel

private theorem recordedPrefixes13 : cells13.all (prefixRecordedQ (NQ.ofFrac 137 500)) = true := by
  decide +kernel

private theorem recordedBlock14 : blockRecordedQ (NQ.ofFrac 137 500) (NQ.ofFrac 11 40) = true := by
  decide +kernel

private theorem recordedPrefixes14 : cells14.all (prefixRecordedQ (NQ.ofFrac 11 40)) = true := by
  decide +kernel

private theorem recordedBlock15 : blockRecordedQ (NQ.ofFrac 11 40) (NQ.ofFrac 8 29) = true := by
  decide +kernel

private theorem recordedPrefixes15 : cells15.all (prefixRecordedQ (NQ.ofFrac 8 29)) = true := by
  decide +kernel

/-- The positive minimum cells cover the full R40 band up to half the actual cutoff. -/
theorem positive_recorded_cell_cover {s a : ℝ} (hs₀ : 31 / 120 ≤ s) (hs₁ : s ≤ 8 / 29)
    (ha : 1 / 1000 ≤ a) (has : a ≤ s / 2) : ∃ sel : Selection s a, Recorded sel := by
  by_cases h0 : s ≤ 7 / 27
  · exact select_of_recorded cells0Checked chain0Checked (by decide +kernel)
      (by norm_num [NQ.val, NQ.ofFrac, NQ.den]) (by norm_num [NQ.val, NQ.ofFrac, NQ.den])
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using hs₀)
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using h0) ha has recordedBlock0 recordedPrefixes0
  by_cases h1 : s ≤ 6 / 23
  · exact select_of_recorded cells1Checked chain1Checked (by decide +kernel)
      (by norm_num [NQ.val, NQ.ofFrac, NQ.den]) (by norm_num [NQ.val, NQ.ofFrac, NQ.den])
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using (le_of_not_ge h0))
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using h1) ha has recordedBlock1 recordedPrefixes1
  by_cases h2 : s ≤ 5 / 19
  · exact select_of_recorded cells2Checked chain2Checked (by decide +kernel)
      (by norm_num [NQ.val, NQ.ofFrac, NQ.den]) (by norm_num [NQ.val, NQ.ofFrac, NQ.den])
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using (le_of_not_ge h1))
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using h2) ha has recordedBlock2 recordedPrefixes2
  by_cases h3 : s ≤ 79 / 300
  · exact select_of_recorded cells3Checked chain3Checked (by decide +kernel)
      (by norm_num [NQ.val, NQ.ofFrac, NQ.den]) (by norm_num [NQ.val, NQ.ofFrac, NQ.den])
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using (le_of_not_ge h2))
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using h3) ha has recordedBlock3 recordedPrefixes3
  by_cases h4 : s ≤ 33 / 125
  · exact select_of_recorded cells4Checked chain4Checked (by decide +kernel)
      (by norm_num [NQ.val, NQ.ofFrac, NQ.den]) (by norm_num [NQ.val, NQ.ofFrac, NQ.den])
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using (le_of_not_ge h3))
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using h4) ha has recordedBlock4 recordedPrefixes4
  by_cases h5 : s ≤ 53 / 200
  · exact select_of_recorded cells5Checked chain5Checked (by decide +kernel)
      (by norm_num [NQ.val, NQ.ofFrac, NQ.den]) (by norm_num [NQ.val, NQ.ofFrac, NQ.den])
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using (le_of_not_ge h4))
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using h5) ha has recordedBlock5 recordedPrefixes5
  by_cases h6 : s ≤ 4 / 15
  · exact select_of_recorded cells6Checked chain6Checked (by decide +kernel)
      (by norm_num [NQ.val, NQ.ofFrac, NQ.den]) (by norm_num [NQ.val, NQ.ofFrac, NQ.den])
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using (le_of_not_ge h5))
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using h6) ha has recordedBlock6 recordedPrefixes6
  by_cases h7 : s ≤ 67 / 250
  · exact select_of_recorded cells7Checked chain7Checked (by decide +kernel)
      (by norm_num [NQ.val, NQ.ofFrac, NQ.den]) (by norm_num [NQ.val, NQ.ofFrac, NQ.den])
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using (le_of_not_ge h6))
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using h7) ha has recordedBlock7 recordedPrefixes7
  by_cases h8 : s ≤ 269 / 1000
  · exact select_of_recorded cells8Checked chain8Checked (by decide +kernel)
      (by norm_num [NQ.val, NQ.ofFrac, NQ.den]) (by norm_num [NQ.val, NQ.ofFrac, NQ.den])
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using (le_of_not_ge h7))
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using h8) ha has recordedBlock8 recordedPrefixes8
  by_cases h9 : s ≤ 27 / 100
  · exact select_of_recorded cells9Checked chain9Checked (by decide +kernel)
      (by norm_num [NQ.val, NQ.ofFrac, NQ.den]) (by norm_num [NQ.val, NQ.ofFrac, NQ.den])
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using (le_of_not_ge h8))
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using h9) ha has recordedBlock9 recordedPrefixes9
  by_cases h10 : s ≤ 271 / 1000
  · exact select_of_recorded cells10Checked chain10Checked (by decide +kernel)
      (by norm_num [NQ.val, NQ.ofFrac, NQ.den]) (by norm_num [NQ.val, NQ.ofFrac, NQ.den])
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using (le_of_not_ge h9))
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using h10) ha has recordedBlock10 recordedPrefixes10
  by_cases h11 : s ≤ 34 / 125
  · exact select_of_recorded cells11Checked chain11Checked (by decide +kernel)
      (by norm_num [NQ.val, NQ.ofFrac, NQ.den]) (by norm_num [NQ.val, NQ.ofFrac, NQ.den])
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using (le_of_not_ge h10))
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using h11) ha has recordedBlock11 recordedPrefixes11
  by_cases h12 : s ≤ 273 / 1000
  · exact select_of_recorded cells12Checked chain12Checked (by decide +kernel)
      (by norm_num [NQ.val, NQ.ofFrac, NQ.den]) (by norm_num [NQ.val, NQ.ofFrac, NQ.den])
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using (le_of_not_ge h11))
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using h12) ha has recordedBlock12 recordedPrefixes12
  by_cases h13 : s ≤ 137 / 500
  · exact select_of_recorded cells13Checked chain13Checked (by decide +kernel)
      (by norm_num [NQ.val, NQ.ofFrac, NQ.den]) (by norm_num [NQ.val, NQ.ofFrac, NQ.den])
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using (le_of_not_ge h12))
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using h13) ha has recordedBlock13 recordedPrefixes13
  by_cases h14 : s ≤ 11 / 40
  · exact select_of_recorded cells14Checked chain14Checked (by decide +kernel)
      (by norm_num [NQ.val, NQ.ofFrac, NQ.den]) (by norm_num [NQ.val, NQ.ofFrac, NQ.den])
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using (le_of_not_ge h13))
      (by simpa [NQ.val, NQ.ofFrac, NQ.den] using h14) ha has recordedBlock14 recordedPrefixes14
  exact select_of_recorded cells15Checked chain15Checked (by decide +kernel)
    (by norm_num [NQ.val, NQ.ofFrac, NQ.den]) (by norm_num [NQ.val, NQ.ofFrac, NQ.den])
    (by simpa [NQ.val, NQ.ofFrac, NQ.den] using (le_of_not_ge h14))
    (by simpa [NQ.val, NQ.ofFrac, NQ.den] using hs₁) ha has recordedBlock15 recordedPrefixes15

end Erdos361.Certificates.Row16R40Cells
