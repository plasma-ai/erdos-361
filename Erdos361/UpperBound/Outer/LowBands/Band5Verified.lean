module

public import Erdos361.UpperBound.Outer.LowBands.Band5Complete
import Erdos361.Certificates.LowBandsDense.Band5ScanThrough27
import Erdos361.UpperBound.Outer.LowBands.Band5Through27.Middle

/-! # The Band 5 upper bound from the finite scan -/

@[expose] public section

namespace Erdos361

/-- The residual bounds and the shifted scan through order 27 give the Band 5 upper bound. -/
theorem semigroupUpperOnBand_five : SemigroupUpperOnBand 5 :=
  semigroupUpperOnBand_five_of_scan_through27 band5_residual_through27
    Certificates.LowBandsDense.Band5Scan.checked_representatives_through27

end Erdos361
