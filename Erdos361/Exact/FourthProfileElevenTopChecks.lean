module

public import Erdos361.Certificates.T4Generator.BlockData
public import Erdos361.Certificates.T4Generator.EarlyTopData

/-! # Strict early-top, quarter and high-rate checks at the two order-eleven cutoffs -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- The cutoffs 400099/1800000 and 229/1000. -/
def elevenCutoff (v : NQ) : Bool :=
  (v.num == 400099 && v.den == 1800000) || (v.num == 229 && v.den == 1000)

/-- A common saving of 1/2000 works for all four lists of auxiliary bounds. -/
def elevenTopBench (B : NQ) : NQ := NQ.tsub B (NQ.ofFrac 1 2000)

/-- Keep the chains of pieces and reduce their benchmarks. -/
def elevenTopEntries (entries : List TopEntry) : List TopEntry :=
  (entries.filter fun t => elevenCutoff t.cutoff).map fun t =>
    { t with bench := elevenTopBench t.bench }

/-- Keep the window cutoffs and lengths and reduce the tuple benchmarks. -/
def elevenHighTuples (tuples : List HighTuple) : List HighTuple :=
  (tuples.filter fun t => elevenCutoff t.cutoff).map fun t =>
    { t with bench := elevenTopBench t.bench }

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem elevenEarlyTop_ok : (elevenTopEntries earlyTopEntries).all topEntryOK = true := by
  decide +kernel

theorem elevenQuarter_ok : (elevenTopEntries quarterEntries).all topEntryOK = true := by
  decide +kernel

theorem elevenHigh5_ok :
    (elevenHighTuples highTuples5).all (highTupleOK 2 9 highCases5) = true := by
  decide +kernel

theorem elevenHigh6_ok :
    (elevenHighTuples highTuples6).all (highTupleOK 2 11 highCases6) = true := by
  decide +kernel

/-- Check that every row still has a witness at the smaller benchmark. -/
def elevenTopOK (r : Run) : Bool :=
  let s := { r with benchmark := elevenTopBench r.benchmark }
  NQ.lt s.benchmark r.benchmark && (r.cells.all fun c => NQ.lt (NQ.ofNat 0) c.lo) &&
    earlyTopOK (elevenTopEntries earlyTopEntries) s &&
    blockOK (elevenTopEntries quarterEntries) (elevenHighTuples highTuples5)
      (elevenHighTuples highTuples6) s

theorem elevenTopRuns_ok :
    [leftCollar0, leftCollar1, leftCollarRepair0, middle10].all elevenTopOK = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
