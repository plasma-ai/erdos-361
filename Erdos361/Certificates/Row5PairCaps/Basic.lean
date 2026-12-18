module

public import Erdos361.Certificates.Cert6C.CheckedTable

/-! # Prime-order receiver certificates at `59/140` -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Row5PairCaps

open Cert6C

/-- The least scale is `3/70` at order eleven and `1/24` at order thirteen. -/
def scaleFloor (e : ℕ) : NQ := if e = 11 then ⟨3, 69⟩ else ⟨1, 23⟩

/-- The common tail height is one half minus the least scale. -/
def tailCeiling (e : ℕ) : NQ := if e = 11 then ⟨16, 34⟩ else ⟨11, 23⟩

/-- The common prefix cutoff. -/
def prefixCutoff : NQ := ⟨59, 139⟩

/-- The zero class obeys the same packing bound as every other label. -/
def zeroCeiling (e : ℕ) : NQ := NQ.tsub prefixCutoff (scaleFloor e)

/-- The target upper bound on the normalized prefix mass. -/
def targetBound : NQ := ⟨1, 9⟩

/-- Check the support coverage and weighted comparison for a half support. -/
abbrev checkBlockAt (e : ℕ) (lo C zeroBound : NQ) (allowDense : Bool) :=
  Cert6C.checkBlockAt e prefixCutoff lo C zeroBound targetBound allowDense

/-- Check that every half support is supplied and its mass bound is proved. -/
abbrev checkTableAt (e : ℕ) (lo C zeroBound : NQ) (allowDense : Bool) :=
  Cert6C.checkTableAt e prefixCutoff lo C zeroBound targetBound allowDense

abbrev checkBlock (e : ℕ) := checkBlockAt e (scaleFloor e) (tailCeiling e) (zeroCeiling e) false

abbrev checkTable (e : ℕ) := checkTableAt e (scaleFloor e) (tailCeiling e) (zeroCeiling e) false

/-- A common floor, tail height and dense-zero bound cover both small-scale cells at order thirteen. -/
def smallFloor : NQ := ⟨21, 4999⟩

def smallTail : NQ := ⟨23, 49⟩

def smallZero : NQ := ⟨53, 139⟩

abbrev checkSmallBlock := checkBlockAt 13 smallFloor smallTail smallZero true

abbrev checkSmallTable := checkTableAt 13 smallFloor smallTail smallZero true

/-- A checked table bounds the scaled mass through `59/140`. -/
theorem bound_of_tableAt {e : ℕ} {lo C zeroBound : NQ} {allowDense : Bool}
    {table : List (List Branch)} {T Q : Finset ℕ} {m : ℕ → ℝ}
    (he : 1 < e) (hodd : Odd e) (hcheck : checkTableAt e lo C zeroBound allowDense table = true)
    (hT : T ∈ halfSupports e) (hQ : Q ⊆ eligible e T)
    (hrows : ReceiverRows e T.toList Q.toList prefixCutoff.val lo.val C.val zeroBound.val m) :
    ∑ r ∈ insert 0 Q, m r ≤ (e : ℝ) * targetBound.val :=
  Cert6C.bound_of_tableAt he hodd hcheck hT hQ hrows

/-- Interpret the full-budget prime tables. -/
theorem bound_of_table {e : ℕ} {table : List (List Branch)} {T Q : Finset ℕ} {m : ℕ → ℝ}
    (he : 1 < e) (hodd : Odd e) (hcheck : checkTable e table = true)
    (hT : T ∈ halfSupports e) (hQ : Q ⊆ eligible e T)
    (hrows : ReceiverRows e T.toList Q.toList prefixCutoff.val (scaleFloor e).val
      (tailCeiling e).val (zeroCeiling e).val m) :
    ∑ r ∈ insert 0 Q, m r ≤ (e : ℝ) * targetBound.val :=
  bound_of_tableAt he hodd hcheck hT hQ hrows

end Erdos361.Certificates.Row5PairCaps
