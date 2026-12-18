module

public import Erdos361.Certificates.Row24Signed.ClassChecker

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

/-- A fixed certificate only reads the cell through its four-class constraint list. -/
theorem ClassEvidence.ok_of_constraints_eq (e : ClassEvidence) {c c' : Cell} {r : ClassIndex}
    (heq : c.fourConstraints r = c'.fourConstraints r) (h : e.ok c' r = true) :
    e.ok c r = true := by
  cases e with
  | empty w =>
    change witnessOK (c.fourConstraints r) (.const (-1)) w = true
    rw [heq]
    exact h
  | rows d =>
    change d.ok c r = true
    unfold ClassCertificate.ok
    rw [heq]
    exact h

end Erdos361.Certificates.Row24Signed
