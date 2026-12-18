module

public import Erdos361.Certificates.T6TripledWidths.Ordinary
public import Erdos361.Certificates.T6TripledWidths.Proper

/-! # Width tables

A table lists ordinary cores, repaired cores with their supports, and minimum-cap covers.
The ramp tables and the tables at the small minimum scales share this form.
-/

@[expose] public section

namespace Erdos361.Certificates.T6TripledWidths

/-- Ordinary cores, repaired cores with their listed supports, and minimum-cap covers. -/
structure WidthTables where
  /-- Cores whose individual caps fit the benchmark. -/
  ordinary : List OrdinaryCore
  /-- Repaired cores with their checked supports. -/
  batches : List (Core × List Case)
  /-- Repaired cores whose proper subsequences one cap comparison bounds. -/
  proper : List (Core × ProperCover)

/-- The order, target and support of every listed core. -/
def WidthTables.keys (T : WidthTables) : List CoreKey :=
  T.ordinary.map OrdinaryCore.key ++ (T.batches.map fun b => b.1.key) ++ (T.proper.map fun b => b.1.key)

/-- Every listed score comparison of a table passes. -/
structure WidthTables.OK (T : WidthTables) : Prop where
  ordinary : T.ordinary.all ordinaryOK = true
  batches : T.batches.all (fun b => b.2.all (caseOK b.1)) = true
  proper : T.proper.all (fun b => properOK b.1 b.2) = true

/-- A listed key belongs to one of the three parts of the table. -/
theorem WidthTables.key_cases {T : WidthTables} {key : CoreKey} (h : key ∈ T.keys) :
    (∃ c ∈ T.ordinary, c.key = key) ∨ (∃ b ∈ T.batches, b.1.key = key) ∨
      ∃ b ∈ T.proper, b.1.key = key := by
  simpa only [WidthTables.keys, List.mem_append, List.mem_map, or_assoc] using h

end Erdos361.Certificates.T6TripledWidths
