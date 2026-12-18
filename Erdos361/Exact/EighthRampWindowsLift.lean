module

public import Erdos361.Exact.EighthRampWindowsRows
public meta import Lean
import Erdos361.UpperBound.Rows.Row22.HalfWord
import Erdos361.UpperBound.Rows.Row22.PrimeReceiver
import Erdos361.UpperBound.Rows.Row22.Assembly
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Strict versions of the Row 22 window comparisons

Retain the release cells, their linear combinations and their
corner values. The physical rows come from the equality hypotheses.
For each final corner comparison the kernel now checks strict
inequality on the same rational numbers.
-/

open Lean Elab Tactic

namespace Erdos361.Reciprocal.EighthRampWindows

/-- Substitute the physical estimates at equality for the estimates
that assumed a strict excess in Row 22. -/
private meta def physicalRows (xs : Array Expr) (body : Expr) : Expr :=
  let inputs n := mkApp (mkAppN (mkConst n) (xs.extract 0 5)) xs[11]!
  body.replace fun e => Id.run do
    if e.isLet && e.letName! == `hcost then return some e
    if !e.isApp then return none
    if e.isAppOfArity ``Row22.profile_le_windowLev 12 then
      return some (mkApp (inputs ``Inputs.lev) e.getAppArgs[5]!)
    if e.isAppOfArity ``Row22.capRamp 14 then
      return some (mkAppN (inputs ``Inputs.pair) (e.getAppArgs.extract 5 9))
    if e.isAppOfArity ``Row22.halfWord_le 16 then
      return some (mkAppN (inputs ``Inputs.half) (e.getAppArgs.extract 5 10))
    if e.isAppOfArity ``Row22.windowBlock_prefix_le 24 then
      let args := e.getAppArgs
      return some (mkAppN (mkConst ``block)
        (args.extract 0 13 ++ #[xs[11]!] ++ args.extract 18 24 ++ #[args[16]!]))
    return none

/-- Recheck the four rational inequalities with strict comparison.
The first part of each interpolation remains a weak inequality. -/
private meta def strictCost (v : Expr) : Expr :=
  let args := v.getAppArgs
  let mix := v.appArg!.replace fun e =>
    if e.isConstOf ``Row22.rectangleMix_le_ramp then some (mkConst ``strict_mix)
    else if e.isConstOf ``Mathlib.Meta.NormNum.isRat_le_true then
      some (mkConst ``Mathlib.Meta.NormNum.isRat_lt_true e.constLevels!)
    else none
  mkAppN (mkConst ``strict_cost) (args.extract 7 11 ++ #[mix])

/-- The final summand of the linear combination is the cost
comparison, with coefficient one. This makes the total strict. -/
private meta def strictTotal (xs : Array Expr) (e : Expr) : Expr :=
  let comb := e.appArg!
  let args := comb.appFn!.appArg!.getAppArgs
  let sum := mkAppN (mkConst ``strict_sum) (args.extract 1 5 ++ args.extract 9 11)
  let total := mkAppN (mkConst ``Mathlib.Tactic.LinearCombination.lt_of_lt
    comb.getAppFn.constLevels!) (comb.getAppArgs.extract 0 8 ++ #[sum, comb.appArg!])
  mkAppN (mkConst ``finish) (xs.extract 0 5 ++ #[xs[11]!, total])

private meta def strictCell (type value : Expr) : MetaM Expr := do
  let goal := mkAppN (mkConst ``StrictRange) type.getAppArgs
  Meta.forallTelescopeReducing goal fun xs _ => do
    let mut e := value
    for _ in [:11] do e := e.bindingBody!
    unless e.isAppOf ``Decidable.byContradiction do throwError "expected a window comparison"
    let body := physicalRows xs (e.appArg!.bindingBody!.instantiateRev xs)
    let proof := body.replace fun t => Id.run do
      let .letE `hcost ty v b nd := t | return none
      let .letE `htop ty' v' endProof nd' := b | return none
      let lt := mkAppN (mkConst ``LT.lt ty.getAppFn.constLevels!)
        #[mkConst ``Real, mkConst ``Real.instLT, ty.appFn!.appArg!, ty.appArg!]
      let last := Expr.letE `htop ty' v' (strictTotal xs endProof) nd'
      return some (.letE `hcost lt (strictCost v) last nd)
    Meta.mkLambdaFVars xs proof

/-- Follow the same tree of adjacent closed intervals. -/
private meta partial def strictWindows (e : Expr) : MetaM Expr := do
  if e.isAppOfArity ``Row22.Range.join 5 then
    let args := e.getAppArgs
    let a ← strictWindows args[3]!
    let b ← strictWindows args[4]!
    return mkAppN (mkConst ``join) (args.extract 0 3 ++ #[a, b])
  let .const name _ := e | throwError "expected a cell or a batch"
  let info ← getConstInfo name
  let some value := info.value? (allowOpaque := true)
    | throwError "missing window proof for {name}"
  if value.isLambda then strictCell info.type value else strictWindows value

elab "strict_windows " id:ident : tactic => withMainContext do
  let name ← realizeGlobalConstNoOverloadWithInfo id
  closeMainGoalUsing `strict_windows fun _ _ => strictWindows (mkConst name)

end Erdos361.Reciprocal.EighthRampWindows
