module

public import Erdos361.Certificates.Row3Triples.Cover

/-! # Strict leaf costs for the tripled pairs of row 3 -/

@[expose] public section

namespace Erdos361.Certificates.Row3Triples

open Row3Caps (mu)

/-- Check just the strict cost comparisons. The key check supplies
the word bounds, column coverage and impossible negative leaves. -/
def strictTree (K : Key) (absent : List ℕ) : Tree → Bool
  | .bound =>
    NQ.lt (((columns K.order absent).map fun r => K.caps.getD r (NQ.ofNat 0)).foldr NQ.add
      (NQ.ofNat 0)) (NQ.nsmul K.order mu)
  | .negative _ _ => true
  | .dual den rows =>
    NQ.lt ((rows.map fun p => NQ.nsmul p.weight (p.bound K.caps)).foldr NQ.add (NQ.ofNat 0))
      (NQ.nsmul den (NQ.nsmul K.order mu))
  | .split r yes no => strictTree K absent yes && strictTree K (r :: absent) no

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem strict_keys : allKeys.all (fun K => strictTree K [] K.tree) = true := by
  decide +kernel

end Erdos361.Certificates.Row3Triples
