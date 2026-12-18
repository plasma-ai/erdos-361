module

public meta import Lean

/-! # Retain the intermediate cost inequality in a Row 6 leaf -/

open Lean Elab Tactic

namespace Erdos361.Reciprocal.FinalDonor14

/-- The release proof introduces the row estimates as local declarations and
then combines them in `hbound`. Keep this proof up to that combination. -/
private meta partial def beforeComparison (e : Expr) : MetaM Expr := do
  match e with
  | .letE n t v b nd =>
    if n == `hbound then return v
    return .letE n t v (← beforeComparison b) nd
  | _ => throwError "expected the local cost inequality"

/-- Reuse the weighted inequality, with the same arguments and local gates.
The new comparison with the benchmark is proved separately. -/
elab "retain_bound " id:ident : tactic => withMainContext do
  let name ← realizeGlobalConstNoOverloadWithInfo id
  let some e := (← getConstInfo name).value? (allowOpaque := true)
    | throwError "missing proof for {name}"
  let mut body := e
  let mut args := #[]
  for _ in [:2] do
    while body.isLambda do
      let n := body.bindingName!
      let x ← if n == `gates then pure (mkConst ``True.intro)
        else do
          let some d := (← getLCtx).findFromUserName? n | throwError "missing binder {n}"
          pure d.toExpr
      args := args.push x
      body := body.bindingBody!
    if body.isApp then body := body.appArg!
  unless body.isLet && body.letName! == `cost do throwError "expected cost"
  let proof ← beforeComparison body
  let target ← getMainTarget
  closeMainGoalUsing `retain_bound fun _ _ => do
    let value := proof.instantiateRev args
    unless ← Meta.isDefEq (← Meta.inferType value) target do throwError "unexpected bound"
    return value

end Erdos361.Reciprocal.FinalDonor14
