module

public import Erdos361.Certificates.Row0FixedTop.Checker

/-! # Generated cases of the fixed-top pair search -/

@[expose] public section

namespace Erdos361.Certificates.Row0FixedTop

/-- Every order and target of the pair search passes. -/
theorem pairCases_ok : pairCases.all (fun p => pairOK p.1 p.2) = true := by decide +kernel

end Erdos361.Certificates.Row0FixedTop
