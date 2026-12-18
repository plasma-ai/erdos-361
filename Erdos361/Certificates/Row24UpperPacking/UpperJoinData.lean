module

public import Erdos361.Certificates.Row24UpperPacking.UpperJoin
public import Erdos361.Certificates.Row24UpperPacking.UpperData

/-! # The upper packing registry and the common 34 cutoff strips -/

@[expose] public section

namespace Erdos361.Certificates.Row24UpperPacking

def checkedUpperCells : List CheckedUpperCell := [
  ⟨cells[0]!, by
    change (cells[0]!).checkGeometry = true ∧ ∃ ws, (cells[0]!).checkReduced ws = true
    exact ⟨upperCell0_geometry, ⟨_, upperCell0_score⟩⟩⟩,
  ⟨cells[1]!, by
    change (cells[1]!).checkGeometry = true ∧ ∃ ws, (cells[1]!).checkReduced ws = true
    exact ⟨upperCell1_geometry, ⟨_, upperCell1_score⟩⟩⟩,
  ⟨cells[2]!, by
    change (cells[2]!).checkGeometry = true ∧ ∃ ws, (cells[2]!).checkReduced ws = true
    exact ⟨upperCell2_geometry, ⟨_, upperCell2_score⟩⟩⟩,
  ⟨cells[3]!, by
    change (cells[3]!).checkGeometry = true ∧ ∃ ws, (cells[3]!).checkReduced ws = true
    exact ⟨upperCell3_geometry, ⟨_, upperCell3_score⟩⟩⟩,
  ⟨cells[4]!, by
    change (cells[4]!).checkGeometry = true ∧ ∃ ws, (cells[4]!).checkReduced ws = true
    exact ⟨upperCell4_geometry, ⟨_, upperCell4_score⟩⟩⟩,
  ⟨cells[5]!, by
    change (cells[5]!).checkGeometry = true ∧ ∃ ws, (cells[5]!).checkReduced ws = true
    exact ⟨upperCell5_geometry, ⟨_, upperCell5_score⟩⟩⟩,
  ⟨cells[6]!, by
    change (cells[6]!).checkGeometry = true ∧ ∃ ws, (cells[6]!).checkReduced ws = true
    exact ⟨upperCell6_geometry, ⟨_, upperCell6_score⟩⟩⟩,
  ⟨cells[7]!, by
    change (cells[7]!).checkGeometry = true ∧ ∃ ws, (cells[7]!).checkReduced ws = true
    exact ⟨upperCell7_geometry, ⟨_, upperCell7_score⟩⟩⟩,
  ⟨cells[8]!, by
    change (cells[8]!).checkGeometry = true ∧ ∃ ws, (cells[8]!).checkReduced ws = true
    exact ⟨upperCell8_geometry, ⟨_, upperCell8_score⟩⟩⟩,
  ⟨cells[9]!, by
    change (cells[9]!).checkGeometry = true ∧ ∃ ws, (cells[9]!).checkReduced ws = true
    exact ⟨upperCell9_geometry, ⟨_, upperCell9_score⟩⟩⟩,
  ⟨cells[10]!, by
    change (cells[10]!).checkGeometry = true ∧ ∃ ws, (cells[10]!).checkReduced ws = true
    exact ⟨upperCell10_geometry, ⟨_, upperCell10_score⟩⟩⟩,
  ⟨cells[11]!, by
    change (cells[11]!).checkGeometry = true ∧ ∃ ws, (cells[11]!).checkReduced ws = true
    exact ⟨upperCell11_geometry, ⟨_, upperCell11_score⟩⟩⟩,
  ⟨cells[12]!, by
    change (cells[12]!).checkGeometry = true ∧ ∃ ws, (cells[12]!).checkReduced ws = true
    exact ⟨upperCell12_geometry, ⟨_, upperCell12_score⟩⟩⟩,
  ⟨cells[13]!, by
    change (cells[13]!).checkGeometry = true ∧ ∃ ws, (cells[13]!).checkReduced ws = true
    exact ⟨upperCell13_geometry, ⟨_, upperCell13_score⟩⟩⟩,
  ⟨cells[14]!, by
    change (cells[14]!).checkGeometry = true ∧ ∃ ws, (cells[14]!).checkReduced ws = true
    exact ⟨upperCell14_geometry, ⟨_, upperCell14_score⟩⟩⟩,
  ⟨cells[15]!, by
    change (cells[15]!).checkGeometry = true ∧ ∃ ws, (cells[15]!).checkReduced ws = true
    exact ⟨upperCell15_geometry, ⟨_, upperCell15_score⟩⟩⟩,
  ⟨cells[16]!, by
    change (cells[16]!).checkGeometry = true ∧ ∃ ws, (cells[16]!).checkReduced ws = true
    exact ⟨upperCell16_geometry, ⟨_, upperCell16_score⟩⟩⟩,
  ⟨cells[17]!, by
    change (cells[17]!).checkGeometry = true ∧ ∃ ws, (cells[17]!).checkReduced ws = true
    exact ⟨upperCell17_geometry, ⟨_, upperCell17_score⟩⟩⟩,
  ⟨cells[18]!, by
    change (cells[18]!).checkGeometry = true ∧ ∃ ws, (cells[18]!).checkReduced ws = true
    exact ⟨upperCell18_geometry, ⟨_, upperCell18_score⟩⟩⟩,
  ⟨cells[19]!, by
    change (cells[19]!).checkGeometry = true ∧ ∃ ws, (cells[19]!).checkReduced ws = true
    exact ⟨upperCell19_geometry, ⟨_, upperCell19_score⟩⟩⟩,
  ⟨cells[20]!, by
    change (cells[20]!).checkGeometry = true ∧ ∃ ws, (cells[20]!).checkReduced ws = true
    exact ⟨upperCell20_geometry, ⟨_, upperCell20_score⟩⟩⟩,
  ⟨cells[21]!, by
    change (cells[21]!).checkGeometry = true ∧ ∃ ws, (cells[21]!).checkReduced ws = true
    exact ⟨upperCell21_geometry, ⟨_, upperCell21_score⟩⟩⟩,
  ⟨cells[22]!, by
    change (cells[22]!).checkGeometry = true ∧ ∃ ws, (cells[22]!).checkReduced ws = true
    exact ⟨upperCell22_geometry, ⟨_, upperCell22_score⟩⟩⟩,
  ⟨cells[23]!, by
    change (cells[23]!).checkGeometry = true ∧ ∃ ws, (cells[23]!).checkReduced ws = true
    exact ⟨upperCell23_geometry, ⟨_, upperCell23_score⟩⟩⟩,
  ⟨cells[24]!, by
    change (cells[24]!).checkGeometry = true ∧ ∃ ws, (cells[24]!).checkReduced ws = true
    exact ⟨upperCell24_geometry, ⟨_, upperCell24_score⟩⟩⟩,
  ⟨cells[25]!, by
    change (cells[25]!).checkGeometry = true ∧ ∃ ws, (cells[25]!).checkReduced ws = true
    exact ⟨upperCell25_geometry, ⟨_, upperCell25_score⟩⟩⟩,
  ⟨cells[26]!, by
    change (cells[26]!).checkGeometry = true ∧ ∃ ws, (cells[26]!).checkReduced ws = true
    exact ⟨upperCell26_geometry, ⟨_, upperCell26_score⟩⟩⟩,
  ⟨cells[27]!, by
    change (cells[27]!).checkGeometry = true ∧ ∃ ws, (cells[27]!).checkReduced ws = true
    exact ⟨upperCell27_geometry, ⟨_, upperCell27_score⟩⟩⟩,
  ⟨cells[28]!, by
    change (cells[28]!).checkGeometry = true ∧ ∃ ws, (cells[28]!).checkReduced ws = true
    exact ⟨upperCell28_geometry, ⟨_, upperCell28_score⟩⟩⟩,
  ⟨cells[29]!, by
    change (cells[29]!).checkGeometry = true ∧ ∃ ws, (cells[29]!).checkReduced ws = true
    exact ⟨upperCell29_geometry, ⟨_, upperCell29_score⟩⟩⟩,
  ⟨cells[30]!, by
    change (cells[30]!).checkGeometry = true ∧ ∃ ws, (cells[30]!).checkReduced ws = true
    exact ⟨upperCell30_geometry, ⟨_, upperCell30_score⟩⟩⟩,
  ⟨cells[31]!, by
    change (cells[31]!).checkGeometry = true ∧ ∃ ws, (cells[31]!).checkReduced ws = true
    exact ⟨upperCell31_geometry, ⟨_, upperCell31_score⟩⟩⟩,
  ⟨cells[32]!, by
    change (cells[32]!).checkGeometry = true ∧ ∃ ws, (cells[32]!).checkReduced ws = true
    exact ⟨upperCell32_geometry, ⟨_, upperCell32_score⟩⟩⟩,
  ⟨cells[33]!, by
    change (cells[33]!).checkGeometry = true ∧ ∃ ws, (cells[33]!).checkReduced ws = true
    exact ⟨upperCell33_geometry, ⟨_, upperCell33_score⟩⟩⟩,
  ⟨cells[34]!, by
    change (cells[34]!).checkGeometry = true ∧ ∃ ws, (cells[34]!).checkReduced ws = true
    exact ⟨upperCell34_geometry, ⟨_, upperCell34_score⟩⟩⟩,
  ⟨cells[35]!, by
    change (cells[35]!).checkGeometry = true ∧ ∃ ws, (cells[35]!).checkReduced ws = true
    exact ⟨upperCell35_geometry, ⟨_, upperCell35_score⟩⟩⟩,
  ⟨cells[36]!, by
    change (cells[36]!).checkGeometry = true ∧ ∃ ws, (cells[36]!).checkReduced ws = true
    exact ⟨upperCell36_geometry, ⟨_, upperCell36_score⟩⟩⟩,
  ⟨cells[37]!, by
    change (cells[37]!).checkGeometry = true ∧ ∃ ws, (cells[37]!).checkReduced ws = true
    exact ⟨upperCell37_geometry, ⟨_, upperCell37_score⟩⟩⟩,
  ⟨cells[38]!, by
    change (cells[38]!).checkGeometry = true ∧ ∃ ws, (cells[38]!).checkReduced ws = true
    exact ⟨upperCell38_geometry, ⟨_, upperCell38_score⟩⟩⟩,
  ⟨cells[39]!, by
    change (cells[39]!).checkGeometry = true ∧ ∃ ws, (cells[39]!).checkReduced ws = true
    exact ⟨upperCell39_geometry, ⟨_, upperCell39_score⟩⟩⟩,
  ⟨cells[40]!, by
    change (cells[40]!).checkGeometry = true ∧ ∃ ws, (cells[40]!).checkReduced ws = true
    exact ⟨upperCell40_geometry, ⟨_, upperCell40_score⟩⟩⟩,
  ⟨cells[41]!, by
    change (cells[41]!).checkGeometry = true ∧ ∃ ws, (cells[41]!).checkReduced ws = true
    exact ⟨upperCell41_geometry, ⟨_, upperCell41_score⟩⟩⟩,
  ⟨cells[42]!, by
    change (cells[42]!).checkGeometry = true ∧ ∃ ws, (cells[42]!).checkReduced ws = true
    exact ⟨upperCell42_geometry, ⟨_, upperCell42_score⟩⟩⟩,
  ⟨cells[43]!, by
    change (cells[43]!).checkGeometry = true ∧ ∃ ws, (cells[43]!).checkReduced ws = true
    exact ⟨upperCell43_geometry, ⟨_, upperCell43_score⟩⟩⟩,
  ⟨cells[44]!, by
    change (cells[44]!).checkGeometry = true ∧ ∃ ws, (cells[44]!).checkReduced ws = true
    exact ⟨upperCell44_geometry, ⟨_, upperCell44_score⟩⟩⟩,
  ⟨cells[45]!, by
    change (cells[45]!).checkGeometry = true ∧ ∃ ws, (cells[45]!).checkReduced ws = true
    exact ⟨upperCell45_geometry, ⟨_, upperCell45_score⟩⟩⟩,
  ⟨cells[46]!, by
    change (cells[46]!).checkGeometry = true ∧ ∃ ws, (cells[46]!).checkReduced ws = true
    exact ⟨upperCell46_geometry, ⟨_, upperCell46_score⟩⟩⟩,
  ⟨cells[47]!, by
    change (cells[47]!).checkGeometry = true ∧ ∃ ws, (cells[47]!).checkReduced ws = true
    exact ⟨upperCell47_geometry, ⟨_, upperCell47_score⟩⟩⟩,
  ⟨cells[48]!, by
    change (cells[48]!).checkGeometry = true ∧ ∃ ws, (cells[48]!).checkReduced ws = true
    exact ⟨upperCell48_geometry, ⟨_, upperCell48_score⟩⟩⟩,
  ⟨cells[49]!, by
    change (cells[49]!).checkCornerCaps = true ∧ (cells[49]!).checkCornerGeometry = true
    exact ⟨Erdos361.Row24.corner49_ok, by decide +kernel⟩⟩,
  ⟨cells[50]!, by
    change (cells[50]!).checkGeometry = true ∧ ∃ ws, (cells[50]!).checkReduced ws = true
    exact ⟨upperCell50_geometry, ⟨_, upperCell50_score⟩⟩⟩,
  ⟨cells[51]!, by
    change (cells[51]!).checkGeometry = true ∧ ∃ ws, (cells[51]!).checkReduced ws = true
    exact ⟨upperCell51_geometry, ⟨_, upperCell51_score⟩⟩⟩,
  ⟨cells[52]!, by
    change (cells[52]!).checkGeometry = true ∧ ∃ ws, (cells[52]!).checkReduced ws = true
    exact ⟨upperCell52_geometry, ⟨_, upperCell52_score⟩⟩⟩,
  ⟨cells[53]!, by
    change (cells[53]!).checkCornerCaps = true ∧ (cells[53]!).checkCornerGeometry = true
    exact ⟨Erdos361.Row24.corner53_ok, by decide +kernel⟩⟩,
  ⟨cells[54]!, by
    change (cells[54]!).checkGeometry = true ∧ ∃ ws, (cells[54]!).checkReduced ws = true
    exact ⟨upperCell54_geometry, ⟨_, upperCell54_score⟩⟩⟩,
  ⟨cells[55]!, by
    change (cells[55]!).checkGeometry = true ∧ ∃ ws, (cells[55]!).checkReduced ws = true
    exact ⟨upperCell55_geometry, ⟨_, upperCell55_score⟩⟩⟩,
  ⟨cells[56]!, by
    change (cells[56]!).checkGeometry = true ∧ ∃ ws, (cells[56]!).checkReduced ws = true
    exact ⟨upperCell56_geometry, ⟨_, upperCell56_score⟩⟩⟩,
  ⟨cells[57]!, by
    change (cells[57]!).checkCornerCaps = true ∧ (cells[57]!).checkCornerGeometry = true
    exact ⟨Erdos361.Row24.corner57_ok, by decide +kernel⟩⟩,
  ⟨cells[58]!, by
    change (cells[58]!).checkGeometry = true ∧ ∃ ws, (cells[58]!).checkReduced ws = true
    exact ⟨upperCell58_geometry, ⟨_, upperCell58_score⟩⟩⟩,
  ⟨cells[59]!, by
    change (cells[59]!).checkGeometry = true ∧ ∃ ws, (cells[59]!).checkReduced ws = true
    exact ⟨upperCell59_geometry, ⟨_, upperCell59_score⟩⟩⟩,
  ⟨cells[60]!, by
    change (cells[60]!).checkGeometry = true ∧ ∃ ws, (cells[60]!).checkReduced ws = true
    exact ⟨upperCell60_geometry, ⟨_, upperCell60_score⟩⟩⟩,
  ⟨cells[61]!, by
    change (cells[61]!).checkCornerCaps = true ∧ (cells[61]!).checkCornerGeometry = true
    exact ⟨Erdos361.Row24.corner61_ok, by decide +kernel⟩⟩,
  ⟨cells[62]!, by
    change (cells[62]!).checkGeometry = true ∧ ∃ ws, (cells[62]!).checkReduced ws = true
    exact ⟨upperCell62_geometry, ⟨_, upperCell62_score⟩⟩⟩,
  ⟨cells[63]!, by
    change (cells[63]!).checkGeometry = true ∧ ∃ ws, (cells[63]!).checkReduced ws = true
    exact ⟨upperCell63_geometry, ⟨_, upperCell63_score⟩⟩⟩,
  ⟨cells[64]!, by
    change (cells[64]!).checkGeometry = true ∧ ∃ ws, (cells[64]!).checkReduced ws = true
    exact ⟨upperCell64_geometry, ⟨_, upperCell64_score⟩⟩⟩,
  ⟨cells[65]!, by
    change (cells[65]!).checkCornerCaps = true ∧ (cells[65]!).checkCornerGeometry = true
    exact ⟨Erdos361.Row24.corner65_ok, by decide +kernel⟩⟩,
  ⟨cells[66]!, by
    change (cells[66]!).checkGeometry = true ∧ ∃ ws, (cells[66]!).checkReduced ws = true
    exact ⟨upperCell66_geometry, ⟨_, upperCell66_score⟩⟩⟩,
  ⟨cells[67]!, by
    change (cells[67]!).checkGeometry = true ∧ ∃ ws, (cells[67]!).checkReduced ws = true
    exact ⟨upperCell67_geometry, ⟨_, upperCell67_score⟩⟩⟩,
  ⟨cells[68]!, by
    change (cells[68]!).checkGeometry = true ∧ ∃ ws, (cells[68]!).checkReduced ws = true
    exact ⟨upperCell68_geometry, ⟨_, upperCell68_score⟩⟩⟩,
  ⟨cells[69]!, by
    change (cells[69]!).checkCornerCaps = true ∧ (cells[69]!).checkCornerGeometry = true
    exact ⟨Erdos361.Row24.corner69_ok, by decide +kernel⟩⟩,
  ⟨cells[70]!, by
    change (cells[70]!).checkGeometry = true ∧ ∃ ws, (cells[70]!).checkReduced ws = true
    exact ⟨upperCell70_geometry, ⟨_, upperCell70_score⟩⟩⟩,
  ⟨cells[71]!, by
    change (cells[71]!).checkGeometry = true ∧ ∃ ws, (cells[71]!).checkReduced ws = true
    exact ⟨upperCell71_geometry, ⟨_, upperCell71_score⟩⟩⟩,
  ⟨cells[72]!, by
    change (cells[72]!).checkGeometry = true ∧ ∃ ws, (cells[72]!).checkReduced ws = true
    exact ⟨upperCell72_geometry, ⟨_, upperCell72_score⟩⟩⟩,
  ⟨cells[73]!, by
    change (cells[73]!).checkCornerCaps = true ∧ (cells[73]!).checkCornerGeometry = true
    exact ⟨Erdos361.Row24.corner73_ok, by decide +kernel⟩⟩,
  ⟨cells[74]!, by
    change (cells[74]!).checkGeometry = true ∧ ∃ ws, (cells[74]!).checkReduced ws = true
    exact ⟨upperCell74_geometry, ⟨_, upperCell74_score⟩⟩⟩,
  ⟨cells[75]!, by
    change (cells[75]!).checkGeometry = true ∧ ∃ ws, (cells[75]!).checkReduced ws = true
    exact ⟨upperCell75_geometry, ⟨_, upperCell75_score⟩⟩⟩,
  ⟨cells[76]!, by
    change (cells[76]!).checkCornerCaps = true ∧ (cells[76]!).checkCornerGeometry = true
    exact ⟨Erdos361.Row24.corner76_ok, by decide +kernel⟩⟩,
  ⟨cells[77]!, by
    change (cells[77]!).checkCornerCaps = true ∧ (cells[77]!).checkCornerGeometry = true
    exact ⟨Erdos361.Row24.corner77_ok, by decide +kernel⟩⟩,
  ⟨cells[78]!, by
    change (cells[78]!).checkGeometry = true ∧ ∃ ws, (cells[78]!).checkReduced ws = true
    exact ⟨upperCell78_geometry, ⟨_, upperCell78_score⟩⟩⟩,
  ⟨cells[79]!, by
    change (cells[79]!).checkGeometry = true ∧ ∃ ws, (cells[79]!).checkReduced ws = true
    exact ⟨upperCell79_geometry, ⟨_, upperCell79_score⟩⟩⟩,
  ⟨cells[80]!, by
    change (cells[80]!).checkCornerCaps = true ∧ (cells[80]!).checkCornerGeometry = true
    exact ⟨Erdos361.Row24.corner80_ok, by decide +kernel⟩⟩,
  ⟨cells[81]!, by
    change (cells[81]!).checkCornerCaps = true ∧ (cells[81]!).checkCornerGeometry = true
    exact ⟨Erdos361.Row24.corner81_ok, by decide +kernel⟩⟩,
  ⟨cells[82]!, by
    change (cells[82]!).checkGeometry = true ∧ ∃ ws, (cells[82]!).checkReduced ws = true
    exact ⟨upperCell82_geometry, ⟨_, upperCell82_score⟩⟩⟩,
  ⟨cells[83]!, by
    change (cells[83]!).checkGeometry = true ∧ ∃ ws, (cells[83]!).checkReduced ws = true
    exact ⟨upperCell83_geometry, ⟨_, upperCell83_score⟩⟩⟩,
  ⟨cells[84]!, by
    change (cells[84]!).checkCornerCaps = true ∧ (cells[84]!).checkCornerGeometry = true
    exact ⟨Erdos361.Row24.corner84_ok, by decide +kernel⟩⟩,
  ⟨cells[85]!, by
    change (cells[85]!).checkCornerCaps = true ∧ (cells[85]!).checkCornerGeometry = true
    exact ⟨Erdos361.Row24.corner85_ok, by decide +kernel⟩⟩,
  ⟨cells[86]!, by
    change (cells[86]!).checkGeometry = true ∧ ∃ ws, (cells[86]!).checkReduced ws = true
    exact ⟨upperCell86_geometry, ⟨_, upperCell86_score⟩⟩⟩,
  ⟨cells[87]!, by
    change (cells[87]!).checkGeometry = true ∧ ∃ ws, (cells[87]!).checkReduced ws = true
    exact ⟨upperCell87_geometry, ⟨_, upperCell87_score⟩⟩⟩,
  ⟨cells[88]!, by
    change (cells[88]!).checkCornerCaps = true ∧ (cells[88]!).checkCornerGeometry = true
    exact ⟨Erdos361.Row24.corner88_ok, by decide +kernel⟩⟩,
  ⟨cells[89]!, by
    change (cells[89]!).checkCornerCaps = true ∧ (cells[89]!).checkCornerGeometry = true
    exact ⟨Erdos361.Row24.corner89_ok, by decide +kernel⟩⟩,
  ⟨cells[90]!, by
    change (cells[90]!).checkGeometry = true ∧ ∃ ws, (cells[90]!).checkReduced ws = true
    exact ⟨upperCell90_geometry, ⟨_, upperCell90_score⟩⟩⟩,
  ⟨cells[91]!, by
    change (cells[91]!).checkGeometry = true ∧ ∃ ws, (cells[91]!).checkReduced ws = true
    exact ⟨upperCell91_geometry, ⟨_, upperCell91_score⟩⟩⟩,
  ⟨cells[92]!, by
    change (cells[92]!).checkCornerCaps = true ∧ (cells[92]!).checkCornerGeometry = true
    exact ⟨Erdos361.Row24.corner92_ok, by decide +kernel⟩⟩,
  ⟨cells[93]!, by
    change (cells[93]!).checkCornerCaps = true ∧ (cells[93]!).checkCornerGeometry = true
    exact ⟨Erdos361.Row24.corner93_ok, by decide +kernel⟩⟩,
  ⟨cells[94]!, by
    change (cells[94]!).checkGeometry = true ∧ ∃ ws, (cells[94]!).checkReduced ws = true
    exact ⟨upperCell94_geometry, ⟨_, upperCell94_score⟩⟩⟩,
  ⟨cells[95]!, by
    change (cells[95]!).checkGeometry = true ∧ ∃ ws, (cells[95]!).checkReduced ws = true
    exact ⟨upperCell95_geometry, ⟨_, upperCell95_score⟩⟩⟩,
  ⟨cells[96]!, by
    change (cells[96]!).checkCornerCaps = true ∧ (cells[96]!).checkCornerGeometry = true
    exact ⟨Erdos361.Row24.corner96_ok, by decide +kernel⟩⟩,
  ⟨cells[97]!, by
    change (cells[97]!).checkGeometry = true ∧ ∃ ws, (cells[97]!).checkReduced ws = true
    exact ⟨upperCell97_geometry, ⟨_, upperCell97_score⟩⟩⟩,
  ⟨cells[98]!, by
    change (cells[98]!).checkGeometry = true ∧ ∃ ws, (cells[98]!).checkReduced ws = true
    exact ⟨upperCell98_geometry, ⟨_, upperCell98_score⟩⟩⟩,
  ⟨cells[99]!, by
    change (cells[99]!).checkCornerCaps = true ∧ (cells[99]!).checkCornerGeometry = true
    exact ⟨Erdos361.Row24.corner99_ok, by decide +kernel⟩⟩,
  ⟨cells[100]!, by
    change (cells[100]!).checkGeometry = true ∧ ∃ ws, (cells[100]!).checkReduced ws = true
    exact ⟨upperCell100_geometry, ⟨_, upperCell100_score⟩⟩⟩,
  ⟨cells[101]!, by
    change (cells[101]!).checkGeometry = true ∧ ∃ ws, (cells[101]!).checkReduced ws = true
    exact ⟨upperCell101_geometry, ⟨_, upperCell101_score⟩⟩⟩,
  ⟨cells[102]!, by
    change (cells[102]!).checkCornerCaps = true ∧ (cells[102]!).checkCornerGeometry = true
    exact ⟨Erdos361.Row24.corner102_ok, by decide +kernel⟩⟩,
  ⟨cells[103]!, by
    change (cells[103]!).checkGeometry = true ∧ ∃ ws, (cells[103]!).checkReduced ws = true
    exact ⟨upperCell103_geometry, ⟨_, upperCell103_score⟩⟩⟩]

theorem checkedUpperCells_eq : checkedUpperCells.map CheckedUpperCell.cell = cells := by
  rfl

def upperChains : List (Bool × List ℕ) := [
  (true, [0, 1, 2, 3]),
  (true, [4, 5, 6, 7]),
  (true, [8, 9, 10, 11]),
  (true, [12, 13, 14, 15]),
  (true, [16, 17, 18, 19]),
  (true, [20, 21, 22, 23]),
  (true, [24, 25, 26, 27]),
  (true, [28, 29, 30]),
  (true, [31, 32, 33]),
  (true, [46, 47, 48, 49]),
  (true, [50, 51, 52, 53]),
  (true, [54, 55, 56, 57]),
  (true, [58, 59, 60, 61]),
  (true, [62, 63, 64, 65]),
  (true, [66, 67, 68, 69]),
  (false, [70, 71, 72, 73]),
  (false, [74, 75, 76, 77]),
  (false, [78, 79, 80, 81]),
  (false, [82, 83, 84, 85]),
  (false, [86, 87, 88, 89]),
  (false, [90, 91, 92, 93]),
  (false, [94, 95, 96]),
  (false, [97, 98, 99]),
  (false, [100, 101, 102]),
  (false, [34, 35]),
  (false, [36, 37]),
  (false, [38, 39]),
  (false, [103]),
  (false, [40]),
  (false, [41]),
  (false, [42]),
  (false, [43]),
  (false, [44]),
  (false, [45])]

def upperJoins : List (Row24Signed.Cell × (Bool × List ℕ)) :=
  Row24Signed.x7ReduceCells.zip upperChains

theorem upperJoins_source : upperJoins.map Prod.fst = Row24Signed.x7ReduceCells := by
  rfl

theorem upperJoins_ok :
    upperJoins.all (fun (c, mode) => (upperSlab c mode).okFor (cells.map Cell.toSigned)) = true := by
  decide +kernel

end Erdos361.Certificates.Row24UpperPacking
