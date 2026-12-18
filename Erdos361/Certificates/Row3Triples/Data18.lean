module

public import Erdos361.Certificates.Row3Triples.Checker

/-! # Generated data for the tripled pair of row 3: order 18 -/

@[expose] public section

namespace Erdos361.Certificates.Row3Triples

/-- The keys of order 18. -/
def keys18 : List Key := [
  { order := 18, target := 6, support := [0, 1, 9, 10, 11, 17],
    masks := [134659, 204575, 262079, 262143],
    caps := [⟨67, 219⟩, ⟨91, 659⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨67, 219⟩, ⟨91, 659⟩, ⟨23, 263⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨23, 263⟩],
    tree := (.split 9 (.split 1 (.split 10 (.split 11 (.dual 2 [⟨0, [17], 0, 2⟩, ⟨1, [1, 1, 11], 1, 1⟩, ⟨1, [10, 10, 11], 1, 1⟩, ⟨2, [9, 11, 11, 11], 0, 2⟩]) .bound) .bound) .bound) .bound) },
  { order := 18, target := 6, support := [0, 4, 5, 9, 13, 17],
    masks := [139825, 227129, 262079, 262143],
    caps := [⟨67, 219⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨91, 659⟩, ⟨23, 263⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨67, 219⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨91, 659⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨23, 263⟩],
    tree := (.split 9 (.split 4 (.split 13 (.split 5 (.dual 1 [⟨0, [4], 0, 1⟩, ⟨0, [13], 0, 1⟩, ⟨0, [17], 0, 1⟩, ⟨2, [5, 5, 5, 9], 0, 1⟩]) .bound) .bound) .bound) .bound) },
  { order := 18, target := 6, support := [0, 5, 7, 9, 11, 16],
    masks := [68257, 89789, 262079, 262143],
    caps := [⟨67, 219⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨23, 263⟩, ⟨0, 0⟩, ⟨91, 659⟩, ⟨0, 0⟩, ⟨67, 219⟩, ⟨0, 0⟩, ⟨23, 263⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨91, 659⟩, ⟨0, 0⟩],
    tree := (.split 9 (.split 7 (.split 16 (.split 5 (.dual 2 [⟨0, [11], 0, 2⟩, ⟨1, [5, 7, 7], 1, 1⟩, ⟨1, [5, 16, 16], 1, 1⟩, ⟨2, [5, 5, 5, 9], 0, 2⟩]) .bound) .bound) .bound) .bound) }]

theorem keys18_ok : keys18.all keyOK = true := by decide +kernel

end Erdos361.Certificates.Row3Triples
