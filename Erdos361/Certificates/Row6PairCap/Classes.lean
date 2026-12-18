module

public import Erdos361.Certificates.Kernel

/-! # The truncated pair-cap classes of the row 6 small scales

The fifteen classes `(l, C)` specify a least scale `l` and a tail height `C`. The small-scale
cells use their pair caps, and every pair row of the cells fits one of them. -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

/-- The truncated pair-cap classes `(l, C)` of the small scales. -/
def smallClasses : List (NQ × NQ) := [
  (⟨1, 199⟩, ⟨711, 1599⟩), (⟨80, 11906⟩, ⟨713, 1599⟩), (⟨5, 566⟩, ⟨179, 399⟩),
  (⟨1, 99⟩, ⟨717, 1599⟩), (⟨11671, 962999⟩, ⟨9, 19⟩), (⟨5, 377⟩, ⟨1443, 3199⟩),
  (⟨3, 199⟩, ⟨723, 1599⟩), (⟨7, 399⟩, ⟨727, 1599⟩), (⟨1, 49⟩, ⟨73, 159⟩),
  (⟨9, 399⟩, ⟨733, 1599⟩), (⟨1, 39⟩, ⟨23, 49⟩), (⟨11, 399⟩, ⟨369, 799⟩),
  (⟨3, 99⟩, ⟨739, 1599⟩), (⟨13, 399⟩, ⟨741, 1599⟩), (⟨7, 199⟩, ⟨371, 799⟩)]

end Erdos361.Certificates.Row6PairCap
