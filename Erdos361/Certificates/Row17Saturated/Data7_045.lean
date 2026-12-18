module

public import Erdos361.Certificates.Row17Saturated.Supports
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

/-! # Saturated order 7 support (0, 4, 5) -/

@[expose] public section

namespace Erdos361.Certificates.Row17Saturated.Data7_045

/-- The normalized support and eligible labels. -/
def ctx : Context 3 :=
  ⟨7, 6, [0, 4, 5],
    ![3, 4, 5], ![2, 5, 4]⟩

instance : NeZero ctx.order := ⟨by decide⟩

/-- The eligible-label list is exhaustive and each recorded arity hits the target. -/
theorem context_facts : ContextFacts ctx := by decide +kernel

/-- Sparse multiplier numerators in base-four phase order. -/
def table : Array (Cert 3) := #[
  ⟨1, []⟩,
  ⟨1, [(.width 0, 14), (.word 0 [0, 0], 7), (.lowMissing 0, 7)]⟩,
  ⟨3, [(.width 0, 70), (.middleLower 0, 14), (.middleMissing 0, 21)]⟩,
  ⟨3, [(.width 0, 2000), (.highCut 0, 1000)]⟩,
  ⟨45, [(.word 5 [1, 1], 25000), (.lowCut 1, 19622), (.lowMissing 1, 252), (.lowCharge 1, 126)]⟩,
  ⟨90, [(.word 5 [1, 1], 49475), (.word 0 [0, 0], 315), (.lowCharge 0, 630), (.lowCut 1, 39139), (.lowMissing 1, 189), (.lowCharge 1, 252)]⟩,
  ⟨30, [(.word 5 [1, 1], 16550), (.middleCharge 0, 210), (.lowCut 1, 13093), (.lowMissing 1, 63), (.lowCharge 1, 84)]⟩,
  ⟨45, [(.width 0, 630), (.word 5 [1, 1], 24475), (.highCut 0, 315), (.lowCut 1, 19202), (.lowMissing 1, 252), (.lowCharge 1, 126)]⟩,
  ⟨5, [(.word 5 [1, 1], 2770), (.middleUpper 1, 2216), (.middleCharge 1, 14)]⟩,
  ⟨30, [(.word 5 [1, 1], 16445), (.word 0 [0, 0], 105), (.lowCharge 0, 210), (.middleUpper 1, 13156), (.middleCharge 1, 84)]⟩,
  ⟨45, [(.width 0, 378), (.word 5 [1, 1], 24545), (.middleMissing 0, 189), (.middleCharge 0, 126), (.middleUpper 1, 19636), (.middleCharge 1, 126)]⟩,
  ⟨15, [(.width 0, 210), (.word 5 [1, 1], 8135), (.highCut 0, 105), (.middleUpper 1, 6508), (.middleCharge 1, 42)]⟩,
  ⟨2, [(.width 1, 28), (.word 5 [1, 1], 7)]⟩,
  ⟨2, [(.width 0, 28), (.width 1, 28), (.word 5 [1, 1], 7), (.word 0 [0, 0], 14), (.lowMissing 0, 14)]⟩,
  ⟨2, [(.width 0, 28), (.width 1, 28), (.word 5 [1, 1], 7), (.middleMissing 0, 14)]⟩,
  ⟨2, [(.width 0, 1310), (.width 1, 28), (.word 5 [1, 1], 7), (.highCut 0, 655)]⟩,
  ⟨4, [(.word 5 [2, 2, 2], 1600), (.lowCut 2, 2365), (.lowMissing 2, 21), (.lowCharge 2, 14)]⟩,
  ⟨72, [(.width 0, 24770), (.word 5 [0, 2], 23846), (.lowCut 0, 11083), (.lowMissing 0, 378), (.lowCut 2, 11671), (.lowCharge 2, 252)]⟩,
  ⟨72, [(.width 0, 24770), (.word 5 [0, 2], 12385), (.word 5 [2, 2, 2], 11461), (.lowCut 2, 22754), (.lowMissing 2, 378), (.lowCharge 2, 252)]⟩,
  ⟨76, [(.width 0, 24770), (.word 5 [2, 2, 2], 15538), (.highCut 0, 12385), (.lowCut 2, 22642), (.lowMissing 2, 399), (.lowCharge 2, 266)]⟩,
  ⟨60, [(.word 4 [1, 2], 420), (.word 5 [1, 1], 32890), (.lowCut 1, 26081), (.lowMissing 1, 231), (.lowCharge 1, 168), (.lowCharge 2, 210)]⟩,
  ⟨60, [(.word 5 [1, 1], 32750), (.word 5 [0, 2], 420), (.lowCharge 0, 420), (.lowCut 1, 26011), (.lowMissing 1, 21), (.lowCharge 1, 168), (.lowCharge 2, 210)]⟩,
  ⟨180, [(.word 4 [1, 2], 1260), (.word 5 [1, 1], 97970), (.middleCharge 0, 1260), (.lowCut 1, 78313), (.lowMissing 1, 63), (.lowCharge 1, 504), (.lowCharge 2, 630)]⟩,
  ⟨20, [(.width 0, 280), (.word 4 [1, 2], 140), (.word 5 [1, 1], 10730), (.highCut 0, 140), (.lowCut 1, 8507), (.lowMissing 1, 77), (.lowCharge 1, 56), (.lowCharge 2, 70)]⟩,
  ⟨380, [(.word 4 [1, 2], 199440), (.middleUpper 1, 79776), (.middleCharge 1, 1064), (.lowCut 2, 96927), (.lowMissing 2, 1463), (.lowCharge 2, 1330)]⟩,
  ⟨380, [(.width 0, 5320), (.word 4 [1, 2], 194540), (.word 5 [0, 2], 2660), (.middleUpper 1, 77816), (.middleCharge 1, 1064), (.lowCut 2, 95807), (.lowMissing 2, 1463), (.lowCharge 2, 1330)]⟩,
  ⟨380, [(.word 4 [1, 2], 198040), (.middleCharge 0, 2660), (.middleUpper 1, 79216), (.middleCharge 1, 1064), (.lowCut 2, 97557), (.lowMissing 2, 133), (.lowCharge 2, 1330)]⟩,
  ⟨380, [(.width 0, 5320), (.word 4 [1, 2], 195240), (.highCut 0, 2660), (.middleUpper 1, 78096), (.middleCharge 1, 1064), (.lowCut 2, 94827), (.lowMissing 2, 1463), (.lowCharge 2, 1330)]⟩,
  ⟨72, [(.width 1, 24770), (.word 4 [1, 2], 12385), (.word 5 [2, 2, 2], 11461), (.lowCut 2, 22754), (.lowMissing 2, 378), (.lowCharge 2, 252)]⟩,
  ⟨72, [(.width 0, 23762), (.width 1, 1008), (.word 4 [1, 2], 504), (.word 5 [0, 2], 12259), (.word 5 [2, 2, 2], 11083), (.lowMissing 0, 378), (.lowCut 2, 22754), (.lowCharge 2, 252)]⟩,
  ⟨72, [(.width 0, 23762), (.width 1, 1008), (.word 4 [1, 2], 504), (.word 5 [0, 2], 11881), (.word 5 [2, 2, 2], 11461), (.lowCut 2, 22754), (.lowMissing 2, 378), (.lowCharge 2, 252)]⟩,
  ⟨76, [(.width 0, 23762), (.width 1, 1064), (.word 4 [1, 2], 532), (.word 5 [2, 2, 2], 15398), (.highCut 0, 11881), (.lowCut 2, 22698), (.lowMissing 2, 399), (.lowCharge 2, 266)]⟩,
  ⟨2, [(.middleCharge 2, 7)]⟩,
  ⟨2, [(.width 0, 28), (.width 2, 28), (.word 5 [0, 2], 28), (.lowMissing 0, 14), (.middleUpper 2, 7)]⟩,
  ⟨5, [(.width 0, 70), (.width 2, 14), (.word 5 [0, 2], 7), (.middleMissing 0, 28), (.middleCharge 2, 14)]⟩,
  ⟨6, [(.width 0, 3986), (.highCut 0, 1993), (.middleCharge 2, 21)]⟩,
  ⟨180, [(.word 5 [1, 1], 99650), (.lowCut 1, 78523), (.lowMissing 1, 693), (.lowCharge 1, 504), (.middleCharge 2, 630)]⟩,
  ⟨180, [(.word 5 [1, 1], 98600), (.word 0 [0, 0], 630), (.lowCharge 0, 1260), (.lowCut 1, 78313), (.lowMissing 1, 63), (.lowCharge 1, 504), (.middleCharge 2, 630)]⟩,
  ⟨180, [(.word 5 [1, 1], 98950), (.middleCharge 0, 1260), (.lowCut 1, 78593), (.lowMissing 1, 63), (.lowCharge 1, 504), (.middleCharge 2, 630)]⟩,
  ⟨180, [(.width 0, 2520), (.word 5 [1, 1], 97550), (.highCut 0, 1260), (.lowCut 1, 76843), (.lowMissing 1, 693), (.lowCharge 1, 504), (.middleCharge 2, 630)]⟩,
  ⟨90, [(.word 5 [1, 1], 49685), (.middleUpper 1, 39748), (.middleCharge 1, 252), (.middleCharge 2, 315)]⟩,
  ⟨90, [(.word 5 [1, 1], 49160), (.word 0 [0, 0], 315), (.lowCharge 0, 630), (.middleUpper 1, 39328), (.middleCharge 1, 252), (.middleCharge 2, 315)]⟩,
  ⟨30, [(.word 5 [1, 1], 16445), (.middleCharge 0, 210), (.middleUpper 1, 13156), (.middleCharge 1, 84), (.middleCharge 2, 105)]⟩,
  ⟨90, [(.width 0, 1260), (.word 5 [1, 1], 48635), (.highCut 0, 630), (.middleUpper 1, 38908), (.middleCharge 1, 252), (.middleCharge 2, 315)]⟩,
  ⟨1, [(.width 1, 14), (.width 2, 14), (.word 4 [1, 2], 7)]⟩,
  ⟨1, [(.width 0, 14), (.width 1, 14), (.width 2, 14), (.word 4 [1, 2], 7), (.word 5 [0, 2], 14), (.lowMissing 0, 7), (.middleUpper 2, 7)]⟩,
  ⟨1, [(.width 1, 14), (.width 2, 14), (.word 4 [1, 2], 7), (.middleCharge 0, 14)]⟩,
  ⟨3, [(.width 0, 1930), (.width 1, 42), (.width 2, 42), (.word 4 [1, 2], 21), (.highCut 0, 965)]⟩,
  ⟨2, [(.width 2, 28), (.highCut 2, 7)]⟩,
  ⟨2, [(.width 0, 28), (.width 2, 28), (.word 5 [0, 2], 14), (.word 0 [0, 0], 7), (.lowMissing 0, 14)]⟩,
  ⟨2, [(.width 0, 28), (.width 2, 28), (.middleMissing 0, 14), (.highCut 2, 7)]⟩,
  ⟨2, [(.width 0, 1310), (.width 2, 28), (.highCut 0, 655), (.highCut 2, 7)]⟩,
  ⟨15, [(.width 2, 210), (.word 4 [1, 2], 105), (.word 5 [1, 1], 8135), (.lowCut 1, 6424), (.lowMissing 1, 84), (.lowCharge 1, 42)]⟩,
  ⟨10, [(.width 2, 140), (.word 5 [1, 1], 5400), (.word 5 [0, 2], 70), (.lowCharge 0, 70), (.lowCut 1, 4271), (.lowMissing 1, 21), (.lowCharge 1, 28)]⟩,
  ⟨90, [(.width 2, 1260), (.word 4 [1, 2], 630), (.word 5 [1, 1], 48460), (.middleCharge 0, 630), (.lowCut 1, 38579), (.lowMissing 1, 189), (.lowCharge 1, 252)]⟩,
  ⟨15, [(.width 0, 210), (.width 2, 210), (.word 4 [1, 2], 105), (.word 5 [1, 1], 7960), (.highCut 0, 105), (.lowCut 1, 6284), (.lowMissing 1, 84), (.lowCharge 1, 42)]⟩,
  ⟨45, [(.width 2, 630), (.word 4 [1, 2], 315), (.word 5 [1, 1], 24335), (.middleUpper 1, 19594), (.middleCharge 1, 126)]⟩,
  ⟨45, [(.width 2, 630), (.word 5 [1, 1], 24230), (.word 5 [0, 2], 315), (.lowCharge 0, 315), (.middleUpper 1, 19384), (.middleCharge 1, 126)]⟩,
  ⟨45, [(.width 2, 630), (.word 4 [1, 2], 315), (.word 5 [1, 1], 24160), (.middleCharge 0, 315), (.middleUpper 1, 19454), (.middleCharge 1, 126)]⟩,
  ⟨45, [(.width 0, 630), (.width 2, 630), (.word 4 [1, 2], 315), (.word 5 [1, 1], 23810), (.highCut 0, 315), (.middleUpper 1, 19174), (.middleCharge 1, 126)]⟩,
  ⟨1, [(.width 1, 14), (.width 2, 14), (.word 4 [1, 2], 7)]⟩,
  ⟨2, [(.width 0, 28), (.width 1, 28), (.width 2, 28), (.word 5 [1, 1], 7), (.word 5 [0, 2], 14), (.word 0 [0, 0], 7), (.lowMissing 0, 14)]⟩,
  ⟨1, [(.width 1, 14), (.width 2, 14), (.word 4 [1, 2], 7), (.middleCharge 0, 14)]⟩,
  ⟨3, [(.width 0, 1930), (.width 1, 42), (.width 2, 42), (.word 4 [1, 2], 21), (.highCut 0, 965)]⟩
]

/-- The multiplier array covers every choice of phases for this support. -/
theorem table_ok : TableOK ctx table := by
  decide +kernel

end Erdos361.Certificates.Row17Saturated.Data7_045
