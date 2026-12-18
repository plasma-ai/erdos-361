module

public import Erdos361.Certificates.BandsCoupled.Band12Data

/-! # Kernel checks 0 of band 12 -/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

/-- A kernel check of band 12, estimated 5 s. -/
theorem b12_0_tabs_ok :
    tablesOK 360360 12 b12_0_top b12_0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_0_integral_ok :
    integralOK 360360 12 b12_0_top b12_0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 9 s. -/
theorem b12_0_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_0_top b12_0
      ⟨4182079, 3124999999⟩ b12_0_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 4 s. -/
theorem b12_1_tabs_ok :
    tablesOK 360360 12 b12_1_top b12_1 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_1_a0_h_ok :
    anchorHeadOK 360360 12 b12_1_a0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 20 s. -/
theorem b12_1_a0_s0_ok :
    altsOK 360360 12 b12_1_top b12_1_a0 0 17 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 19 s. -/
theorem b12_1_a0_s1_ok :
    altsOK 360360 12 b12_1_top b12_1_a0 17 14 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 19 s. -/
theorem b12_1_a0_s2_ok :
    altsOK 360360 12 b12_1_top b12_1_a0 31 12 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 19 s. -/
theorem b12_1_a0_s3_ok :
    altsOK 360360 12 b12_1_top b12_1_a0 43 10 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 16 s. -/
theorem b12_1_a0_s4_ok :
    altsOK 360360 12 b12_1_top b12_1_a0 53 7 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_1_a1_h_ok :
    anchorHeadOK 360360 12 b12_1_a1 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 19 s. -/
theorem b12_1_a1_s0_ok :
    altsOK 360360 12 b12_1_top b12_1_a1 0 15 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 19 s. -/
theorem b12_1_a1_s1_ok :
    altsOK 360360 12 b12_1_top b12_1_a1 15 12 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 19 s. -/
theorem b12_1_a1_s2_ok :
    altsOK 360360 12 b12_1_top b12_1_a1 27 10 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 17 s. -/
theorem b12_1_a1_s3_ok :
    altsOK 360360 12 b12_1_top b12_1_a1 37 8 = true := by
  decide +kernel

end Erdos361.Certificates.BandsCoupled
