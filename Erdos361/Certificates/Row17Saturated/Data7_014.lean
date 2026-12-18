module

public import Erdos361.Certificates.Row17Saturated.Supports
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

/-! # Saturated order 7 support (0, 1, 4) -/

@[expose] public section

namespace Erdos361.Certificates.Row17Saturated.Data7_014

/-- The normalized support and eligible labels. -/
def ctx : Context 3 :=
  ⟨7, 6, [0, 1, 4],
    ![1, 3, 4], ![6, 2, 5]⟩

instance : NeZero ctx.order := ⟨by decide⟩

/-- The eligible-label list is exhaustive and each recorded arity hits the target. -/
theorem context_facts : ContextFacts ctx := by decide +kernel

/-- Sparse multiplier numerators in base-four phase order. -/
def table : Array (Cert 3) := #[
  ⟨1, []⟩,
  ⟨6, [(.word 4 [0, 0], 3600), (.lowCut 0, 2351), (.lowMissing 0, 35), (.lowCharge 0, 14)]⟩,
  ⟨15, [(.word 4 [0, 0], 8979), (.middleUpper 0, 5986), (.middleCharge 0, 35)]⟩,
  ⟨2, [(.width 0, 28), (.word 4 [0, 0], 7)]⟩,
  ⟨1, [(.width 1, 14), (.word 0 [1, 1], 7), (.lowMissing 1, 7)]⟩,
  ⟨30, [(.word 0 [1, 1], 105), (.word 4 [0, 0], 17811), (.lowCut 0, 11734), (.lowMissing 0, 70), (.lowCharge 0, 70), (.lowCharge 1, 210)]⟩,
  ⟨30, [(.word 0 [1, 1], 105), (.word 4 [0, 0], 17769), (.middleUpper 0, 11846), (.middleCharge 0, 70), (.lowCharge 1, 210)]⟩,
  ⟨2, [(.width 0, 28), (.width 1, 28), (.word 0 [1, 1], 14), (.word 4 [0, 0], 7), (.lowMissing 1, 14)]⟩,
  ⟨3, [(.width 1, 70), (.middleLower 1, 14), (.middleMissing 1, 21)]⟩,
  ⟨15, [(.word 4 [0, 0], 8937), (.lowCut 0, 5888), (.lowMissing 0, 35), (.lowCharge 0, 35), (.middleCharge 1, 105)]⟩,
  ⟨15, [(.word 4 [0, 0], 8916), (.middleUpper 0, 5944), (.middleCharge 0, 35), (.middleCharge 1, 105)]⟩,
  ⟨2, [(.width 0, 28), (.width 1, 28), (.word 4 [0, 0], 7), (.middleMissing 1, 14)]⟩,
  ⟨3, [(.width 1, 2000), (.highCut 1, 1000)]⟩,
  ⟨30, [(.width 1, 420), (.word 4 [0, 0], 17622), (.lowCut 0, 11503), (.lowMissing 0, 175), (.lowCharge 0, 70), (.highCut 1, 210)]⟩,
  ⟨3, [(.width 1, 42), (.word 4 [0, 0], 1758), (.middleUpper 0, 1172), (.middleCharge 0, 7), (.highCut 1, 21)]⟩,
  ⟨2, [(.width 0, 28), (.width 1, 1310), (.word 4 [0, 0], 7), (.highCut 1, 655)]⟩,
  ⟨55, [(.word 1 [2, 2, 2], 25000), (.lowCut 2, 29538), (.lowMissing 2, 308), (.lowCharge 2, 154)]⟩,
  ⟨150, [(.word 1 [0, 2], 1050), (.word 4 [0, 0], 88908), (.lowCut 0, 58607), (.lowMissing 0, 665), (.lowCharge 0, 350), (.lowCharge 2, 420)]⟩,
  ⟨390, [(.word 1 [0, 2], 224475), (.middleUpper 0, 74825), (.middleCharge 0, 910), (.lowCut 2, 86969), (.lowMissing 2, 1729), (.lowCharge 2, 1092)]⟩,
  ⟨55, [(.width 0, 770), (.word 1 [0, 2], 385), (.word 1 [2, 2, 2], 24405), (.lowCut 2, 28978), (.lowMissing 2, 308), (.lowCharge 2, 154)]⟩,
  ⟨110, [(.width 1, 1540), (.word 0 [1, 1], 385), (.word 1 [2, 2, 2], 49125), (.lowCut 2, 58026), (.lowMissing 2, 616), (.lowCharge 2, 308)]⟩,
  ⟨150, [(.word 0 [1, 1], 525), (.word 1 [0, 2], 1050), (.word 4 [0, 0], 87963), (.lowCut 0, 58502), (.lowMissing 0, 140), (.lowCharge 0, 350), (.lowCharge 1, 1050), (.lowCharge 2, 420)]⟩,
  ⟨780, [(.word 0 [1, 1], 2730), (.word 1 [0, 2], 444225), (.middleUpper 0, 148075), (.middleCharge 0, 1820), (.lowCharge 1, 5460), (.lowCut 2, 174778), (.lowMissing 2, 728), (.lowCharge 2, 2184)]⟩,
  ⟨110, [(.width 0, 1540), (.width 1, 1540), (.word 0 [1, 1], 385), (.word 1 [0, 2], 770), (.word 1 [2, 2, 2], 47935), (.lowCut 2, 56906), (.lowMissing 2, 616), (.lowCharge 2, 308)]⟩,
  ⟨110, [(.word 1 [2, 2, 2], 49650), (.middleCharge 1, 770), (.lowCut 2, 59041), (.lowMissing 2, 231), (.lowCharge 2, 308)]⟩,
  ⟨75, [(.word 1 [0, 2], 525), (.word 4 [0, 0], 44139), (.lowCut 0, 29356), (.lowMissing 0, 70), (.lowCharge 0, 175), (.middleCharge 1, 525), (.lowCharge 2, 210)]⟩,
  ⟨195, [(.word 1 [0, 2], 111450), (.middleUpper 0, 37150), (.middleCharge 0, 455), (.middleCharge 1, 1365), (.lowCut 2, 43852), (.lowMissing 2, 182), (.lowCharge 2, 546)]⟩,
  ⟨110, [(.width 0, 1540), (.word 1 [0, 2], 770), (.word 1 [2, 2, 2], 48460), (.middleCharge 1, 770), (.lowCut 2, 57921), (.lowMissing 2, 231), (.lowCharge 2, 308)]⟩,
  ⟨100, [(.width 1, 31078), (.word 1 [2, 2, 2], 24265), (.highCut 1, 15539), (.lowCut 2, 28278), (.lowMissing 2, 560), (.lowCharge 2, 280)]⟩,
  ⟨150, [(.width 1, 2100), (.word 1 [0, 2], 1050), (.word 4 [0, 0], 87018), (.lowCut 0, 57347), (.lowMissing 0, 665), (.lowCharge 0, 350), (.highCut 1, 1050), (.lowCharge 2, 420)]⟩,
  ⟨390, [(.width 1, 5460), (.word 1 [0, 2], 219750), (.middleUpper 0, 73250), (.middleCharge 0, 910), (.highCut 1, 2730), (.lowCut 2, 85079), (.lowMissing 2, 1729), (.lowCharge 2, 1092)]⟩,
  ⟨50, [(.width 0, 700), (.width 1, 14874), (.word 1 [0, 2], 350), (.word 1 [2, 2, 2], 12045), (.highCut 1, 7437), (.lowCut 2, 14174), (.lowMissing 2, 280), (.lowCharge 2, 140)]⟩,
  ⟨5, [(.middleCharge 2, 14)]⟩,
  ⟨150, [(.word 4 [0, 0], 89748), (.lowCut 0, 58817), (.lowMissing 0, 665), (.lowCharge 0, 350), (.middleCharge 2, 420)]⟩,
  ⟨75, [(.word 4 [0, 0], 44769), (.middleUpper 0, 29846), (.middleCharge 0, 175), (.middleCharge 2, 210)]⟩,
  ⟨1, [(.width 0, 14), (.width 2, 14), (.word 1 [0, 2], 7)]⟩,
  ⟨10, [(.width 1, 140), (.word 0 [1, 1], 63), (.lowMissing 1, 56), (.middleCharge 2, 28)]⟩,
  ⟨150, [(.word 0 [1, 1], 525), (.word 4 [0, 0], 88803), (.lowCut 0, 58712), (.lowMissing 0, 140), (.lowCharge 0, 350), (.lowCharge 1, 1050), (.middleCharge 2, 420)]⟩,
  ⟨150, [(.word 0 [1, 1], 525), (.word 4 [0, 0], 88593), (.middleUpper 0, 59062), (.middleCharge 0, 350), (.lowCharge 1, 1050), (.middleCharge 2, 420)]⟩,
  ⟨1, [(.width 0, 14), (.width 1, 14), (.width 2, 14), (.word 0 [1, 1], 7), (.word 1 [0, 2], 7), (.lowMissing 1, 7)]⟩,
  ⟨3, [(.width 1, 42), (.width 2, 42), (.word 1 [2, 2, 2], 7), (.middleMissing 1, 21)]⟩,
  ⟨75, [(.word 4 [0, 0], 44559), (.lowCut 0, 29461), (.lowMissing 0, 70), (.lowCharge 0, 175), (.middleCharge 1, 525), (.middleCharge 2, 210)]⟩,
  ⟨75, [(.word 4 [0, 0], 44454), (.middleUpper 0, 29636), (.middleCharge 0, 175), (.middleCharge 1, 525), (.middleCharge 2, 210)]⟩,
  ⟨1, [(.width 0, 14), (.width 2, 14), (.word 1 [0, 2], 7), (.middleCharge 1, 14)]⟩,
  ⟨5, [(.width 1, 3324), (.highCut 1, 1662), (.middleCharge 2, 14)]⟩,
  ⟨150, [(.width 1, 2100), (.word 4 [0, 0], 87858), (.lowCut 0, 57557), (.lowMissing 0, 665), (.lowCharge 0, 350), (.highCut 1, 1050), (.middleCharge 2, 420)]⟩,
  ⟨75, [(.width 1, 1050), (.word 4 [0, 0], 43824), (.middleUpper 0, 29216), (.middleCharge 0, 175), (.highCut 1, 525), (.middleCharge 2, 210)]⟩,
  ⟨3, [(.width 0, 42), (.width 1, 1930), (.width 2, 42), (.word 1 [0, 2], 21), (.highCut 1, 965)]⟩,
  ⟨5, [(.width 2, 70), (.highCut 2, 14)]⟩,
  ⟨6, [(.word 4 [0, 0], 3600), (.lowCut 0, 2351), (.lowMissing 0, 35), (.lowCharge 0, 14)]⟩,
  ⟨15, [(.width 2, 210), (.word 1 [0, 2], 105), (.word 4 [0, 0], 8769), (.middleUpper 0, 5881), (.middleCharge 0, 35)]⟩,
  ⟨1, [(.width 0, 14), (.width 2, 14), (.word 1 [0, 2], 7)]⟩,
  ⟨5, [(.width 1, 70), (.width 2, 70), (.word 0 [1, 1], 35), (.lowMissing 1, 35), (.highCut 2, 14)]⟩,
  ⟨30, [(.word 0 [1, 1], 105), (.word 4 [0, 0], 17811), (.lowCut 0, 11734), (.lowMissing 0, 70), (.lowCharge 0, 70), (.lowCharge 1, 210)]⟩,
  ⟨30, [(.width 2, 420), (.word 0 [1, 1], 105), (.word 1 [0, 2], 210), (.word 4 [0, 0], 17349), (.middleUpper 0, 11636), (.middleCharge 0, 70), (.lowCharge 1, 210)]⟩,
  ⟨1, [(.width 0, 14), (.width 1, 14), (.width 2, 14), (.word 0 [1, 1], 7), (.word 1 [0, 2], 7), (.lowMissing 1, 7)]⟩,
  ⟨5, [(.width 1, 70), (.width 2, 70), (.middleMissing 1, 35), (.highCut 2, 14)]⟩,
  ⟨15, [(.word 4 [0, 0], 8937), (.lowCut 0, 5888), (.lowMissing 0, 35), (.lowCharge 0, 35), (.middleCharge 1, 105)]⟩,
  ⟨15, [(.width 2, 210), (.word 1 [0, 2], 105), (.word 4 [0, 0], 8706), (.middleUpper 0, 5839), (.middleCharge 0, 35), (.middleCharge 1, 105)]⟩,
  ⟨1, [(.width 0, 14), (.width 2, 14), (.word 1 [0, 2], 7), (.middleCharge 1, 14)]⟩,
  ⟨15, [(.width 1, 9832), (.width 2, 210), (.highCut 1, 4916), (.highCut 2, 42)]⟩,
  ⟨30, [(.width 1, 420), (.word 4 [0, 0], 17622), (.lowCut 0, 11503), (.lowMissing 0, 175), (.lowCharge 0, 70), (.highCut 1, 210)]⟩,
  ⟨3, [(.width 1, 42), (.width 2, 42), (.word 1 [0, 2], 21), (.word 4 [0, 0], 1716), (.middleUpper 0, 1151), (.middleCharge 0, 7), (.highCut 1, 21)]⟩,
  ⟨3, [(.width 0, 42), (.width 1, 1930), (.width 2, 42), (.word 1 [0, 2], 21), (.highCut 1, 965)]⟩
]

/-- The multiplier array covers every choice of phases for this support. -/
theorem table_ok : TableOK ctx table := by
  decide +kernel

end Erdos361.Certificates.Row17Saturated.Data7_014
