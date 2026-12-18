module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledPrimeCaps
public import Erdos361.Certificates.T6SmallTripled.Tiny
public import Erdos361.Certificates.T6SmallTripled.Small

/-! # The width tables at the two small minimum scales

On the tiny scales `0 ≤ a ≤ 1/135` the tails have heights `k*(1+1/135)/3` and the scale floor
is zero. On the small scales `1/135 ≤ a ≤ shortStart` the heights are `k*(1+shortStart)/3` and
the floor is `1/135`. Each table lists every known key of its orders.
-/

@[expose] public section

namespace Erdos361.Row20.TripledPrime

open Erdos361.Certificates.T6TripledWidths Erdos361.Certificates.T6SmallTripled

/-- The tail heights on the tiny minimum scales. -/
def tinyHeight (k : ℕ) : ℚ := k * ((1 + 1 / 135) / 3)

/-- The tail heights on the small minimum scales. -/
def smallHeight (k : ℕ) : ℚ := k * ((1 + scaleFloor) / 3)

/-- The cases of a repaired core list exactly its secondary supports, in census order. -/
def secondaryListed (b : Core × List Case) : Bool :=
  b.2.map Case.labels == secondarySupports b.1

/-- A case list equal to the census covers every secondary support. -/
theorem secondaryCovered_of_listed {b : Core × List Case} (h : secondaryListed b = true) :
    secondaryCovered b = true := by
  have heq : b.2.map Case.labels = secondarySupports b.1 := beq_iff_eq.mp h
  refine List.all_eq_true.mpr fun ls hls => List.any_eq_true.mpr ?_
  rw [← heq] at hls
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hls
  exact ⟨a, ha, beq_self_eq_true _⟩

/-- The width checks of an order whose case lists equal the census, which the kernel compares
in one pass in place of a search for each support. -/
theorem WidthChecksOn.of_listed {F : ℚ} {T : WidthTables} {p : ℕ} {H : ℕ → ℚ}
    (hordinary : (T.ordinary.filter fun c => c.key.order == p).all (fun c =>
      (List.range p).all fun r => capOK F c.key.target H (coreSet p c.key.support) r ((c.cap r : ℚ) / c.denominator)) =
        true)
    (hrepaired : (T.batches.filter fun b => b.1.order == p).all (fun b =>
      (List.range p).all fun r => capOK F b.1.target H (coreSet p b.1.support) r ((b.1.cap r : ℚ) / b.1.denominator)) =
        true)
    (hrows : (T.batches.filter fun b => b.1.order == p).all (fun b => b.2.all fun a =>
      match a.witness with
      | .dual row _ => rowOK p H b.1 row
      | _ => true) = true)
    (hlisted : (T.batches.filter fun b => b.1.order == p).all secondaryListed = true)
    (hproper : (T.proper.filter fun b => b.1.order == p).all (fun c => T.batches.any fun b => b.1.key == c.1.key) =
      true) :
    WidthChecksOn F T p H where
  ordinary := hordinary
  repaired := hrepaired
  rows := hrows
  secondary := List.all_eq_true.mpr fun b hb => by
    rw [secondaryCovered_of_listed (List.all_eq_true.mp hlisted b hb), Bool.true_or]
  proper := hproper

/-- The tiny tables list every known key of orders 13, 17, 23, 26 and 29. -/
theorem tiny_keys :
    knownKeys.all (fun key => !([13, 17, 23, 26, 29].contains key.order) || tinyTables.keys.contains key) =
      true := by
  decide +kernel

/-- The small tables list every known key of orders 13, 17, 23, 26 and 29. -/
theorem small_keys :
    knownKeys.all (fun key => !([13, 17, 23, 26, 29].contains key.order) || smallTables.keys.contains key) =
      true := by
  decide +kernel

/-- The tiny tables apply at order thirteen. -/
theorem tiny_checks13 : WidthChecksOn 0 tinyTables 13 tinyHeight :=
  .of_listed (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The tiny tables apply at order seventeen. -/
theorem tiny_checks17 : WidthChecksOn 0 tinyTables 17 tinyHeight :=
  .of_listed (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The tiny tables apply at order twenty-three. -/
theorem tiny_checks23 : WidthChecksOn 0 tinyTables 23 tinyHeight :=
  .of_listed (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The tiny tables apply at order twenty-six. -/
theorem tiny_checks26 : WidthChecksOn 0 tinyTables 26 tinyHeight :=
  .of_listed (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The tiny tables apply at order twenty-nine. -/
theorem tiny_checks29 : WidthChecksOn 0 tinyTables 29 tinyHeight :=
  .of_listed (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The small tables apply at order thirteen. -/
theorem small_checks13 : WidthChecksOn (1 / 135) smallTables 13 smallHeight :=
  .of_listed (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The small tables apply at order seventeen. -/
theorem small_checks17 : WidthChecksOn (1 / 135) smallTables 17 smallHeight :=
  .of_listed (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The small tables apply at order twenty-three. -/
theorem small_checks23 : WidthChecksOn (1 / 135) smallTables 23 smallHeight :=
  .of_listed (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The small tables apply at order twenty-six. -/
theorem small_checks26 : WidthChecksOn (1 / 135) smallTables 26 smallHeight :=
  .of_listed (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The small tables apply at order twenty-nine. -/
theorem small_checks29 : WidthChecksOn (1 / 135) smallTables 29 smallHeight :=
  .of_listed (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end Erdos361.Row20.TripledPrime
