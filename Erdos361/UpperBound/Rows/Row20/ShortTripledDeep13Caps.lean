module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledPrimeCaps

/-! # Checking the order-thirteen width caps against the physical tail height -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row20.Deep13

open Erdos361.Certificates.T6TripledWidths

/-- The original checked one-copy tail height also covers the shorter
physical tails at the ramp rate. -/
def tailHeight : ℚ := 1019715670642746 / 3221583750000000

/-- The height used for each power in the order-thirteen width check. -/
def certifiedHeights (k : ℕ) : ℚ := (k : ℚ) * tailHeight

theorem cast_certifiedHeights (k : ℕ) :
    (certifiedHeights k : ℝ) = (k : ℝ) * tailHeight := by
  simp only [certifiedHeights, Rat.cast_mul, Rat.cast_natCast]

abbrev scoreCutoff := TripledPrime.scoreCutoff

abbrev scaleFloor := TripledPrime.scaleFloor

abbrev coreSet := TripledPrime.coreSet 13

abbrev tailIndex := @TripledPrime.tailIndex 13

abbrev floorAt := TripledPrime.floorAt scaleFloor 1 certifiedHeights (p := 13)

abbrev pureArity := TripledPrime.pureArity 13 1

abbrev capAt := TripledPrime.capAt scaleFloor 1 certifiedHeights (p := 13)

abbrev capOK := TripledPrime.capOK scaleFloor 1 certifiedHeights (p := 13)

abbrev rowBound := TripledPrime.rowBound 1 certifiedHeights (p := 13)

abbrev rowOK := TripledPrime.rowOK 13 certifiedHeights

/-- The order-thirteen table is an instance of the common prime-width checker. -/
theorem width_checks : TripledPrime.WidthChecks 13 certifiedHeights := by
  constructor <;> decide +kernel

/-- Every ordinary order-thirteen cap follows from the fixed physical height. -/
theorem ordinary13_cap {c : OrdinaryCore} (hc : c ∈ ordinaryCores) (ho : c.key.order = 13)
    {r : ℕ} (hr : r < 13) : capOK (coreSet c.key.support) r ((c.cap r : ℚ) / c.denominator) = true := by
  have ht : c.key.target = 1 := by
    have hall : (ordinaryCores.filter fun x => x.key.order == 13).all (fun x => x.key.target == 1) = true := by
      decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp hall c (List.mem_filter.mpr ⟨hc, by simp [ho]⟩))
  simpa only [ht] using width_checks.ordinary_cap hc ho hr

/-- Every repaired order-thirteen cap follows from the fixed physical height. -/
theorem repaired13_cap {b : Core × List Case} (hb : b ∈ batches) (ho : b.1.order = 13)
    {r : ℕ} (hr : r < 13) : capOK (coreSet b.1.support) r ((b.1.cap r : ℚ) / b.1.denominator) = true := by
  have ht : b.1.target = 1 := by
    have hall : (batches.filter fun x => x.1.order == 13).all (fun x => x.1.target == 1) = true := by
      decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp hall b (List.mem_filter.mpr ⟨hb, by simp [ho]⟩))
  simpa only [ht] using width_checks.repaired_cap hb ho hr

/-- Every repaired order-thirteen row is bounded by its physical tail or
zero-receiver inequality. -/
theorem repaired13_row {b : Core × List Case} (hb : b ∈ batches) (ho : b.1.order = 13)
    {a : Case} (ha : a ∈ b.2) {row : WordRow} {d : ℕ} (h : a.witness = .dual row d) :
    rowOK b.1 row = true :=
  width_checks.repaired_row hb ho ha h

/-- The order-thirteen census uses only ordinary caps and the explicit repairs. -/
theorem proper_order_ne13 {b : Core × ProperCover} (hb : b ∈ properBatches) : b.1.order ≠ 13 := by
  intro ho
  have hnil : properBatches.filter (fun b => b.1.order == 13) = [] := by decide +kernel
  have hm : b ∈ properBatches.filter (fun b => b.1.order == 13) := List.mem_filter.mpr ⟨hb, by simp [ho]⟩
  rw [hnil] at hm
  exact List.not_mem_nil hm

end Erdos361.Row20.Deep13
