module

public meta import Lean

/-! # Reuse the physical row inequalities for signed packing certificates -/

open Lean Elab Tactic

namespace Erdos361.Reciprocal

/-- The signed comparison proofs pass the physical inequalities as the last
argument to the certificate soundness theorem. Retain their local hypotheses. -/
private meta partial def signedRows (e : Expr) : MetaM Expr := do
  match e with
  | .letE n t v b nd =>
    if v.isAppOf `Erdos361.Certificates.Row24Signed.Certificate.sound ||
        v.isAppOf `Erdos361.Certificates.Row24Signed.Certificate.soundWith ||
        v.isAppOf `Erdos361.Certificates.Row24Signed.ClassCertificate.sound then
      return v.appArg!
    return .letE n t v (← signedRows b) nd
  | _ => throwError "expected a signed certificate comparison"

/-- Supply the row inequalities to the tightness theorem using an application
of the corresponding signed comparison theorem. -/
elab "retain_signed_rows " h:term : tactic => withMainContext do
  let proof ← instantiateMVars (← elabTerm h none)
  let .const name _ := proof.getAppFn | throwError "expected a signed comparison theorem"
  let some e := (← getConstInfo name).value? (allowOpaque := true)
    | throwError "missing proof for {name}"
  let args := proof.getAppArgs
  let mut body := e
  for _ in args do
    unless body.isLambda do throwError "unexpected proof for {name}"
    body := body.bindingBody!
  let rows ← signedRows body
  let target ← getMainTarget
  closeMainGoalUsing `retain_signed_rows fun _ _ => do
    let value := rows.instantiateRev args
    unless ← Meta.isDefEq (← Meta.inferType value) target do throwError "unexpected row bound"
    return value

end Erdos361.Reciprocal
