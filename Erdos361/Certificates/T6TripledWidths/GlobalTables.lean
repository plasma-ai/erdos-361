module

public import Erdos361.Certificates.T6TripledWidths.CoreCoverage
public import Erdos361.Certificates.T6TripledWidths.Tables

/-! # The ramp width tables as one table -/

@[expose] public section

namespace Erdos361.Certificates.T6TripledWidths

/-- The ordinary, repaired and minimum-cap tables for the ramp. -/
def globalTables : WidthTables := ⟨ordinaryCores, batches, properBatches⟩

/-- The ramp tables list exactly the known keys. -/
theorem globalTables_keys : globalTables.keys = knownKeys := rfl

/-- The ramp tables pass their score checks. -/
theorem globalTables_ok : globalTables.OK := ⟨ordinaryCores_ok, batches_ok, proper_batches_ok⟩

end Erdos361.Certificates.T6TripledWidths
