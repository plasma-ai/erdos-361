module

public import Erdos361.Certificates.Row17Saturated.Supports
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

/-! # Saturated order 7 support (0, 2, 5) -/

@[expose] public section

namespace Erdos361.Certificates.Row17Saturated.Data7_025

/-- The normalized support and eligible labels. -/
def ctx : Context 3 :=
  ⟨7, 6, [0, 2, 5],
    ![2, 3, 5], ![3, 2, 4]⟩

instance : NeZero ctx.order := ⟨by decide⟩

/-- The eligible-label list is exhaustive and each recorded arity hits the target. -/
theorem context_facts : ContextFacts ctx := by decide +kernel

/-- Sparse multiplier numerators in base-four phase order. -/
def table : Array (Cert 3) := #[
  ⟨1, []⟩,
  ⟨21, [(.word 2 [0, 0], 9000), (.lowCut 0, 11804), (.lowMissing 0, 98), (.lowCharge 0, 98)]⟩,
  ⟨3, [(.middleCharge 0, 28)]⟩,
  ⟨3, [(.width 0, 84), (.highCut 0, 28)]⟩,
  ⟨1, [(.width 1, 14), (.word 0 [1, 1], 7), (.lowMissing 1, 7)]⟩,
  ⟨42, [(.width 1, 588), (.word 0 [1, 1], 147), (.word 2 [0, 0], 17685), (.lowCut 0, 23188), (.lowMissing 0, 196), (.lowCharge 0, 196)]⟩,
  ⟨6, [(.width 1, 84), (.word 0 [1, 1], 35), (.middleCharge 0, 28), (.lowMissing 1, 28)]⟩,
  ⟨3, [(.width 0, 84), (.width 1, 42), (.word 0 [1, 1], 21), (.highCut 0, 28), (.lowMissing 1, 21)]⟩,
  ⟨3, [(.width 1, 70), (.middleLower 1, 14), (.middleMissing 1, 21)]⟩,
  ⟨21, [(.width 1, 294), (.word 2 [0, 0], 8811), (.lowCut 0, 11552), (.lowMissing 0, 98), (.lowCharge 0, 98), (.middleLower 1, 147)]⟩,
  ⟨15, [(.width 1, 182), (.middleCharge 0, 70), (.middleLower 1, 28), (.middleMissing 1, 63), (.middleCharge 1, 14)]⟩,
  ⟨3, [(.width 0, 42), (.width 1, 42), (.highCut 0, 14), (.middleMissing 1, 21)]⟩,
  ⟨3, [(.width 1, 2000), (.highCut 1, 1000)]⟩,
  ⟨39, [(.width 1, 12392), (.word 2 [0, 0], 8748), (.lowCut 0, 11300), (.lowMissing 0, 182), (.lowCharge 0, 182), (.highCut 1, 6196)]⟩,
  ⟨9, [(.width 1, 5972), (.middleCharge 0, 42), (.highCut 1, 2986)]⟩,
  ⟨9, [(.width 0, 126), (.width 1, 5888), (.highCut 0, 42), (.highCut 1, 2944)]⟩,
  ⟨4, [(.word 5 [2, 2, 2], 1600), (.lowCut 2, 2365), (.lowMissing 2, 21), (.lowCharge 2, 14)]⟩,
  ⟨84, [(.word 2 [0, 0], 35790), (.word 5 [2, 2, 2], 196), (.lowCut 0, 47083), (.lowMissing 0, 245), (.lowCharge 0, 392), (.lowCharge 2, 294)]⟩,
  ⟨60, [(.word 5 [2, 2, 2], 23888), (.middleCharge 0, 280), (.lowCut 2, 35447), (.lowMissing 2, 175), (.lowCharge 2, 210)]⟩,
  ⟨108, [(.width 0, 37155), (.word 5 [2, 2, 2], 23384), (.highCut 0, 12385), (.lowCut 2, 34131), (.lowMissing 2, 567), (.lowCharge 2, 378)]⟩,
  ⟨72, [(.width 1, 24770), (.word 5 [1, 2], 23846), (.lowCut 1, 11083), (.lowMissing 1, 378), (.lowCut 2, 11671), (.lowCharge 2, 252)]⟩,
  ⟨84, [(.width 1, 1176), (.word 5 [1, 2], 588), (.word 2 [0, 0], 35118), (.lowCut 0, 46187), (.lowMissing 0, 245), (.lowCharge 0, 392), (.lowCharge 2, 294)]⟩,
  ⟨216, [(.width 1, 72014), (.word 5 [1, 2], 71594), (.middleCharge 0, 1008), (.lowCut 1, 34957), (.lowMissing 1, 630), (.lowCut 2, 35041), (.lowCharge 2, 756)]⟩,
  ⟨108, [(.width 0, 35643), (.width 1, 1512), (.word 5 [1, 2], 23888), (.highCut 0, 11881), (.lowCut 1, 22565), (.lowMissing 1, 567), (.lowCut 2, 11566), (.lowCharge 2, 378)]⟩,
  ⟨72, [(.width 1, 24770), (.word 5 [1, 2], 12385), (.word 5 [2, 2, 2], 11461), (.lowCut 2, 22754), (.lowMissing 2, 378), (.lowCharge 2, 252)]⟩,
  ⟨84, [(.width 1, 1176), (.word 5 [1, 2], 588), (.word 2 [0, 0], 35118), (.lowCut 0, 46187), (.lowMissing 0, 245), (.lowCharge 0, 392), (.lowCharge 2, 294)]⟩,
  ⟨216, [(.width 1, 72014), (.word 5 [1, 2], 36007), (.word 5 [2, 2, 2], 35587), (.middleCharge 0, 1008), (.lowCut 2, 69998), (.lowMissing 2, 630), (.lowCharge 2, 756)]⟩,
  ⟨108, [(.width 0, 35643), (.width 1, 1512), (.word 5 [1, 2], 756), (.word 5 [2, 2, 2], 23132), (.highCut 0, 11881), (.lowCut 2, 34131), (.lowMissing 2, 567), (.lowCharge 2, 378)]⟩,
  ⟨76, [(.width 1, 24770), (.word 5 [2, 2, 2], 15538), (.highCut 1, 12385), (.lowCut 2, 22642), (.lowMissing 2, 399), (.lowCharge 2, 266)]⟩,
  ⟨312, [(.width 1, 96518), (.word 2 [0, 0], 70887), (.word 5 [2, 2, 2], 728), (.lowCut 0, 92150), (.lowMissing 0, 910), (.lowCharge 0, 1456), (.highCut 1, 48259), (.lowCharge 2, 1092)]⟩,
  ⟨228, [(.width 1, 72014), (.word 5 [2, 2, 2], 47566), (.middleCharge 0, 1064), (.highCut 1, 36007), (.lowCut 2, 69886), (.lowMissing 2, 665), (.lowCharge 2, 798)]⟩,
  ⟨228, [(.width 0, 3192), (.width 1, 71286), (.word 5 [2, 2, 2], 46726), (.highCut 0, 1064), (.highCut 1, 35643), (.lowCut 2, 68094), (.lowMissing 2, 1197), (.lowCharge 2, 798)]⟩,
  ⟨2, [(.middleCharge 2, 7)]⟩,
  ⟨84, [(.word 2 [0, 0], 35874), (.lowCut 0, 47195), (.lowMissing 0, 245), (.lowCharge 0, 392), (.middleCharge 2, 294)]⟩,
  ⟨6, [(.middleCharge 0, 28), (.middleCharge 2, 21)]⟩,
  ⟨6, [(.width 0, 84), (.highCut 0, 28), (.middleCharge 2, 21)]⟩,
  ⟨2, [(.width 1, 28), (.width 2, 28), (.word 5 [1, 2], 28), (.lowMissing 1, 14), (.middleUpper 2, 7)]⟩,
  ⟨84, [(.width 1, 1176), (.word 0 [1, 1], 294), (.word 2 [0, 0], 35244), (.lowCut 0, 46355), (.lowMissing 0, 245), (.lowCharge 0, 392), (.middleCharge 2, 294)]⟩,
  ⟨12, [(.width 1, 112), (.width 2, 168), (.word 5 [1, 2], 84), (.word 0 [1, 1], 21), (.middleCharge 0, 56), (.lowMissing 1, 42), (.lowCharge 1, 28)]⟩,
  ⟨6, [(.width 0, 84), (.width 1, 84), (.width 2, 84), (.word 5 [1, 2], 84), (.highCut 0, 28), (.lowMissing 1, 42), (.middleUpper 2, 21)]⟩,
  ⟨5, [(.width 1, 70), (.width 2, 14), (.word 5 [1, 2], 7), (.middleMissing 1, 28), (.middleCharge 2, 14)]⟩,
  ⟨84, [(.width 1, 1176), (.word 2 [0, 0], 35118), (.lowCut 0, 46187), (.lowMissing 0, 245), (.lowCharge 0, 392), (.middleLower 1, 588), (.middleCharge 2, 294)]⟩,
  ⟨8, [(.width 0, 28), (.word 2 [0, 0], 7), (.middleCharge 0, 28), (.middleCharge 1, 56), (.middleCharge 2, 28)]⟩,
  ⟨6, [(.width 0, 84), (.highCut 0, 28), (.middleCharge 1, 63), (.middleCharge 2, 21)]⟩,
  ⟨6, [(.width 1, 3986), (.highCut 1, 1993), (.middleCharge 2, 21)]⟩,
  ⟨312, [(.width 1, 96154), (.word 2 [0, 0], 71433), (.lowCut 0, 92878), (.lowMissing 0, 910), (.lowCharge 0, 1456), (.highCut 1, 48077), (.middleCharge 2, 1092)]⟩,
  ⟨18, [(.width 1, 11902), (.middleCharge 0, 84), (.highCut 1, 5951), (.middleCharge 2, 63)]⟩,
  ⟨18, [(.width 0, 252), (.width 1, 11734), (.highCut 0, 84), (.highCut 1, 5867), (.middleCharge 2, 63)]⟩,
  ⟨2, [(.width 2, 28), (.highCut 2, 7)]⟩,
  ⟨42, [(.width 2, 588), (.word 2 [0, 0], 17685), (.lowCut 0, 23188), (.lowMissing 0, 196), (.lowCharge 0, 196), (.highCut 2, 147)]⟩,
  ⟨6, [(.width 2, 84), (.middleCharge 0, 28), (.highCut 2, 21)]⟩,
  ⟨6, [(.width 0, 84), (.width 2, 84), (.highCut 0, 28), (.highCut 2, 21)]⟩,
  ⟨2, [(.width 1, 28), (.width 2, 28), (.word 5 [1, 2], 14), (.word 0 [1, 1], 7), (.lowMissing 1, 14)]⟩,
  ⟨21, [(.width 1, 294), (.width 2, 294), (.word 5 [1, 2], 147), (.word 2 [0, 0], 8685), (.lowCut 0, 11384), (.lowMissing 0, 98), (.lowCharge 0, 98)]⟩,
  ⟨12, [(.width 1, 112), (.width 2, 168), (.word 5 [1, 2], 84), (.word 0 [1, 1], 21), (.middleCharge 0, 56), (.lowMissing 1, 42), (.lowCharge 1, 28)]⟩,
  ⟨6, [(.width 0, 84), (.width 1, 84), (.width 2, 84), (.word 5 [1, 2], 42), (.word 0 [1, 1], 21), (.highCut 0, 28), (.lowMissing 1, 42)]⟩,
  ⟨2, [(.width 1, 28), (.width 2, 28), (.middleMissing 1, 14), (.highCut 2, 7)]⟩,
  ⟨42, [(.width 1, 588), (.width 2, 588), (.word 2 [0, 0], 17307), (.lowCut 0, 22684), (.lowMissing 0, 196), (.lowCharge 0, 196), (.middleLower 1, 294), (.highCut 2, 147)]⟩,
  ⟨6, [(.width 2, 84), (.middleCharge 0, 28), (.middleCharge 1, 56), (.highCut 2, 21)]⟩,
  ⟨6, [(.width 0, 84), (.width 2, 84), (.highCut 0, 28), (.middleCharge 1, 84), (.highCut 2, 21)]⟩,
  ⟨2, [(.width 1, 1310), (.width 2, 28), (.highCut 1, 655), (.highCut 2, 7)]⟩,
  ⟨78, [(.width 1, 23776), (.width 2, 1092), (.word 2 [0, 0], 17559), (.lowCut 0, 22684), (.lowMissing 0, 364), (.lowCharge 0, 364), (.highCut 1, 11888), (.highCut 2, 273)]⟩,
  ⟨18, [(.width 1, 11734), (.width 2, 252), (.middleCharge 0, 84), (.highCut 1, 5867), (.highCut 2, 63)]⟩,
  ⟨18, [(.width 0, 252), (.width 1, 11566), (.width 2, 252), (.highCut 0, 84), (.highCut 1, 5783), (.highCut 2, 63)]⟩
]

/-- The multiplier array covers every choice of phases for this support. -/
theorem table_ok : TableOK ctx table := by
  decide +kernel

end Erdos361.Certificates.Row17Saturated.Data7_025
