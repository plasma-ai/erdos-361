module

public import Erdos361.Certificates.Row17Saturated.Supports
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

/-! # Saturated order 7 support (0, 1, 2) -/

@[expose] public section

namespace Erdos361.Certificates.Row17Saturated.Data7_012

/-- The normalized support and eligible labels. -/
def ctx : Context 3 :=
  ⟨7, 6, [0, 1, 2],
    ![1, 2, 3], ![6, 3, 2]⟩

instance : NeZero ctx.order := ⟨by decide⟩

/-- The eligible-label list is exhaustive and each recorded arity hits the target. -/
theorem context_facts : ContextFacts ctx := by decide +kernel

/-- Sparse multiplier numerators in base-four phase order. -/
def table : Array (Cert 3) := #[
  ⟨1, []⟩,
  ⟨42, [(.word 2 [0, 0, 0, 0], 18000), (.lowCut 0, 23657), (.lowMissing 0, 245), (.lowCharge 0, 98)]⟩,
  ⟨3, [(.middleCharge 0, 7)]⟩,
  ⟨3, [(.width 0, 42), (.highCut 0, 7)]⟩,
  ⟨21, [(.word 2 [1, 1], 9000), (.lowCut 1, 11804), (.lowMissing 1, 98), (.lowCharge 1, 98)]⟩,
  ⟨42, [(.word 2 [0, 0, 1], 294), (.word 2 [0, 0, 0, 0], 17706), (.lowCut 0, 23559), (.lowMissing 0, 147), (.lowCharge 0, 98), (.lowCharge 1, 196)]⟩,
  ⟨42, [(.word 2 [1, 1], 17958), (.middleCharge 0, 98), (.lowCut 1, 23601), (.lowMissing 1, 147), (.lowCharge 1, 196)]⟩,
  ⟨21, [(.width 0, 294), (.word 2 [1, 1], 8853), (.highCut 0, 49), (.lowCut 1, 11608), (.lowMissing 1, 98), (.lowCharge 1, 98)]⟩,
  ⟨3, [(.middleCharge 1, 28)]⟩,
  ⟨42, [(.word 2 [0, 0, 0, 0], 17916), (.lowCut 0, 23643), (.lowMissing 0, 147), (.lowCharge 0, 98), (.middleCharge 1, 196)]⟩,
  ⟨3, [(.middleCharge 0, 7), (.middleCharge 1, 14)]⟩,
  ⟨3, [(.width 0, 42), (.highCut 0, 7), (.middleCharge 1, 14)]⟩,
  ⟨3, [(.width 1, 84), (.highCut 1, 28)]⟩,
  ⟨42, [(.width 1, 588), (.word 2 [0, 0, 0, 0], 17664), (.lowCut 0, 23209), (.lowMissing 0, 245), (.lowCharge 0, 98), (.highCut 1, 196)]⟩,
  ⟨3, [(.width 0, 42), (.width 1, 42), (.middleMissing 0, 7), (.highCut 1, 14)]⟩,
  ⟨3, [(.width 0, 42), (.width 1, 42), (.highCut 0, 7), (.highCut 1, 14)]⟩,
  ⟨1, [(.width 2, 14), (.word 0 [2, 2], 7), (.lowMissing 2, 7)]⟩,
  ⟨42, [(.width 2, 588), (.word 2 [0, 2], 294), (.word 2 [0, 0, 0, 0], 17580), (.lowCut 0, 23195), (.lowMissing 0, 245), (.lowCharge 0, 98)]⟩,
  ⟨3, [(.width 0, 42), (.width 2, 778), (.word 2 [0, 2], 1104), (.middleUpper 0, 361), (.lowCut 2, 694), (.lowMissing 2, 21)]⟩,
  ⟨2, [(.width 0, 28), (.width 2, 28), (.word 0 [2, 2], 7), (.word 2 [0, 2], 14), (.lowMissing 2, 14)]⟩,
  ⟨21, [(.width 2, 294), (.word 1 [1, 2], 147), (.word 2 [1, 1], 8769), (.lowCut 1, 11594), (.lowMissing 1, 98), (.lowCharge 1, 98)]⟩,
  ⟨42, [(.width 2, 588), (.word 2 [0, 2], 294), (.word 2 [0, 0, 1], 294), (.word 2 [0, 0, 0, 0], 17286), (.lowCut 0, 23097), (.lowMissing 0, 147), (.lowCharge 0, 98), (.lowCharge 1, 196)]⟩,
  ⟨42, [(.width 2, 588), (.word 2 [1, 1], 17538), (.word 2 [0, 2], 294), (.middleUpper 0, 98), (.middleCharge 0, 98), (.lowCut 1, 23041), (.lowMissing 1, 147), (.lowCharge 1, 196)]⟩,
  ⟨21, [(.width 0, 294), (.width 2, 294), (.word 2 [1, 1], 8685), (.word 2 [0, 2], 147), (.lowCut 1, 11384), (.lowMissing 1, 98), (.lowCharge 1, 98)]⟩,
  ⟨6, [(.width 2, 84), (.word 0 [2, 2], 35), (.middleCharge 1, 28), (.lowMissing 2, 28)]⟩,
  ⟨42, [(.width 2, 588), (.word 2 [0, 2], 294), (.word 2 [0, 0, 0, 0], 17496), (.lowCut 0, 23181), (.lowMissing 0, 147), (.lowCharge 0, 98), (.middleCharge 1, 196)]⟩,
  ⟨72, [(.width 0, 1008), (.width 2, 17902), (.word 2 [0, 2], 26517), (.middleUpper 0, 8671), (.middleCharge 1, 336), (.lowCut 2, 17230), (.lowMissing 2, 336)]⟩,
  ⟨12, [(.width 0, 168), (.width 2, 112), (.word 0 [2, 2], 21), (.word 2 [0, 2], 84), (.middleCharge 1, 56), (.lowMissing 2, 42), (.lowCharge 2, 28)]⟩,
  ⟨3, [(.width 1, 84), (.width 2, 42), (.word 0 [2, 2], 21), (.highCut 1, 28), (.lowMissing 2, 21)]⟩,
  ⟨42, [(.width 1, 588), (.width 2, 588), (.word 2 [0, 2], 294), (.word 2 [0, 0, 0, 0], 17244), (.lowCut 0, 22747), (.lowMissing 0, 245), (.lowCharge 0, 98), (.highCut 1, 196)]⟩,
  ⟨33, [(.width 0, 462), (.width 1, 8832), (.width 2, 462), (.word 2 [0, 2], 8832), (.middleUpper 0, 2867), (.highCut 1, 2944), (.lowCut 2, 8370), (.lowMissing 2, 231)]⟩,
  ⟨6, [(.width 0, 84), (.width 1, 84), (.width 2, 84), (.word 0 [2, 2], 21), (.word 2 [0, 2], 42), (.highCut 1, 28), (.lowMissing 2, 42)]⟩,
  ⟨3, [(.width 2, 70), (.middleLower 2, 14), (.middleMissing 2, 21)]⟩,
  ⟨42, [(.width 2, 588), (.word 2 [0, 2], 294), (.word 2 [0, 0, 0, 0], 17580), (.lowCut 0, 23195), (.lowMissing 0, 245), (.lowCharge 0, 98)]⟩,
  ⟨1, [(.width 0, 2), (.width 2, 14), (.word 2 [0, 2], 1), (.middleCharge 0, 2), (.middleMissing 2, 6)]⟩,
  ⟨3, [(.width 0, 42), (.width 2, 42), (.highCut 0, 7), (.middleMissing 2, 21)]⟩,
  ⟨21, [(.width 2, 294), (.word 2 [1, 1], 8811), (.lowCut 1, 11552), (.lowMissing 1, 98), (.lowCharge 1, 98), (.middleLower 2, 147)]⟩,
  ⟨42, [(.width 2, 588), (.word 2 [0, 2], 294), (.word 2 [0, 0, 1], 294), (.word 2 [0, 0, 0, 0], 17286), (.lowCut 0, 23097), (.lowMissing 0, 147), (.lowCharge 0, 98), (.lowCharge 1, 196)]⟩,
  ⟨42, [(.width 2, 588), (.word 2 [1, 1], 17580), (.middleCharge 0, 98), (.lowCut 1, 23097), (.lowMissing 1, 147), (.lowCharge 1, 196), (.middleLower 2, 294)]⟩,
  ⟨21, [(.width 0, 294), (.width 2, 294), (.word 2 [1, 1], 8685), (.word 2 [0, 2], 147), (.lowCut 1, 11384), (.lowMissing 1, 98), (.lowCharge 1, 98)]⟩,
  ⟨15, [(.width 2, 182), (.middleCharge 1, 70), (.middleLower 2, 28), (.middleMissing 2, 63), (.middleCharge 2, 14)]⟩,
  ⟨42, [(.width 2, 588), (.word 2 [0, 2], 294), (.word 2 [0, 0, 0, 0], 17496), (.lowCut 0, 23181), (.lowMissing 0, 147), (.lowCharge 0, 98), (.middleCharge 1, 196)]⟩,
  ⟨3, [(.middleCharge 0, 7), (.middleCharge 1, 14), (.middleCharge 2, 21)]⟩,
  ⟨3, [(.width 0, 42), (.highCut 0, 7), (.middleCharge 1, 14), (.middleCharge 2, 28)]⟩,
  ⟨3, [(.width 1, 42), (.width 2, 42), (.highCut 1, 14), (.middleMissing 2, 21)]⟩,
  ⟨42, [(.width 1, 588), (.width 2, 588), (.word 2 [0, 2], 294), (.word 2 [0, 0, 0, 0], 17244), (.lowCut 0, 22747), (.lowMissing 0, 245), (.lowCharge 0, 98), (.highCut 1, 196)]⟩,
  ⟨3, [(.width 0, 42), (.width 1, 42), (.middleMissing 0, 7), (.highCut 1, 14), (.middleCharge 2, 28)]⟩,
  ⟨3, [(.width 0, 42), (.width 1, 42), (.highCut 0, 7), (.highCut 1, 14), (.middleCharge 2, 42)]⟩,
  ⟨3, [(.width 2, 2000), (.highCut 2, 1000)]⟩,
  ⟨156, [(.width 2, 49666), (.word 2 [0, 0, 0, 0], 34929), (.lowCut 0, 45298), (.lowMissing 0, 910), (.lowCharge 0, 364), (.highCut 2, 24833)]⟩,
  ⟨9, [(.width 2, 5986), (.middleCharge 0, 21), (.highCut 2, 2993)]⟩,
  ⟨9, [(.width 0, 126), (.width 2, 5902), (.highCut 0, 21), (.highCut 2, 2951)]⟩,
  ⟨39, [(.width 2, 12392), (.word 2 [1, 1], 8748), (.lowCut 1, 11300), (.lowMissing 1, 182), (.lowCharge 1, 182), (.highCut 2, 6196)]⟩,
  ⟨156, [(.width 2, 48294), (.word 2 [0, 0, 1], 1092), (.word 2 [0, 0, 0, 0], 34719), (.lowCut 0, 46110), (.lowMissing 0, 546), (.lowCharge 0, 364), (.lowCharge 1, 728), (.highCut 2, 24147)]⟩,
  ⟨156, [(.width 2, 48182), (.word 2 [1, 1], 35727), (.middleCharge 0, 364), (.lowCut 1, 46362), (.lowMissing 1, 546), (.lowCharge 1, 728), (.highCut 2, 24091)]⟩,
  ⟨39, [(.width 0, 546), (.width 2, 11902), (.word 2 [1, 1], 8790), (.highCut 0, 91), (.lowCut 1, 11356), (.lowMissing 1, 182), (.lowCharge 1, 182), (.highCut 2, 5951)]⟩,
  ⟨9, [(.width 2, 5972), (.middleCharge 1, 42), (.highCut 2, 2986)]⟩,
  ⟨156, [(.width 2, 48070), (.word 2 [0, 0, 0, 0], 35643), (.lowCut 0, 46614), (.lowMissing 0, 546), (.lowCharge 0, 364), (.middleCharge 1, 728), (.highCut 2, 24035)]⟩,
  ⟨3, [(.width 2, 1986), (.middleCharge 0, 7), (.middleCharge 1, 14), (.highCut 2, 993)]⟩,
  ⟨3, [(.width 0, 42), (.width 2, 1958), (.highCut 0, 7), (.middleCharge 1, 14), (.highCut 2, 979)]⟩,
  ⟨9, [(.width 1, 126), (.width 2, 5888), (.highCut 1, 42), (.highCut 2, 2944)]⟩,
  ⟨156, [(.width 1, 2184), (.width 2, 47594), (.word 2 [0, 0, 0, 0], 35013), (.lowCut 0, 45410), (.lowMissing 0, 910), (.lowCharge 0, 364), (.highCut 1, 728), (.highCut 2, 23797)]⟩,
  ⟨3, [(.width 1, 42), (.width 2, 1958), (.middleCharge 0, 7), (.highCut 1, 14), (.highCut 2, 979)]⟩,
  ⟨3, [(.width 0, 42), (.width 1, 42), (.width 2, 1930), (.highCut 0, 7), (.highCut 1, 14), (.highCut 2, 965)]⟩
]

/-- The multiplier array covers every choice of phases for this support. -/
theorem table_ok : TableOK ctx table := by
  decide +kernel

end Erdos361.Certificates.Row17Saturated.Data7_012
