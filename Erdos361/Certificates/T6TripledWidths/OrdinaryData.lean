module

public import Erdos361.Certificates.T6TripledWidths.Ordinary0
public import Erdos361.Certificates.T6TripledWidths.Ordinary1
public import Erdos361.Certificates.T6TripledWidths.Ordinary2
public import Erdos361.Certificates.T6TripledWidths.Ordinary3
public import Erdos361.Certificates.T6TripledWidths.Ordinary4
public import Erdos361.Certificates.T6TripledWidths.Ordinary5

/-! # The complete direct-cap table outside order 50

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T6TripledWidths

/-- All ordinary cores outside the dedicated order-50 certificate. -/
def ordinaryCores : List OrdinaryCore :=
  ordinary0 ++ ordinary1 ++ ordinary2 ++ ordinary3 ++ ordinary4 ++ ordinary5

/-- Every ordinary direct comparison in the table passes. -/
theorem ordinaryCores_ok : ordinaryCores.all ordinaryOK = true := by
  simp [ordinaryCores, List.all_append, ordinary0_ok, ordinary1_ok, ordinary2_ok, ordinary3_ok, ordinary4_ok, ordinary5_ok]

/-- The exact number of ordinary cores listed here. -/
theorem ordinaryCore_count : ordinaryCores.length = 262 := by decide +kernel

end Erdos361.Certificates.T6TripledWidths
