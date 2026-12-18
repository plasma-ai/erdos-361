module

public import Erdos361.Certificates.T1Conductor.Checker

/-! # Upper-cutoff conductor strip data -/

@[expose] public section

namespace Erdos361.Certificates.T1Conductor

/-- The conductor gates at order 7, in increasing cutoff order. -/
def gates7 : List Gate := [
  ⟨NQ.ofFrac 9 22, NQ.ofFrac 5 12, NQ.ofFrac 39 100, NQ.ofFrac 5 44⟩,
  ⟨NQ.ofFrac 5 12, NQ.ofFrac 17 40, NQ.ofFrac 39 100, NQ.ofFrac 7 60⟩,
  ⟨NQ.ofFrac 17 40, NQ.ofFrac 7 16, NQ.ofFrac 39 100, NQ.ofFrac 3 25⟩,
  ⟨NQ.ofFrac 7 16, NQ.ofFrac 11 25, NQ.ofFrac 39 100, NQ.ofFrac 1 8⟩,
  ⟨NQ.ofFrac 11 25, NQ.ofFrac 4 9, NQ.ofFrac 39 100, NQ.ofFrac 63 500⟩,
  ⟨NQ.ofFrac 4 9, NQ.ofFrac 9 20, NQ.ofFrac 39 100, NQ.ofFrac 23 180⟩,
  ⟨NQ.ofFrac 9 20, NQ.ofFrac 5 11, NQ.ofFrac 39 100, NQ.ofFrac 13 100⟩,
  ⟨NQ.ofFrac 5 11, NQ.ofFrac 11 24, NQ.ofFrac 39 100, NQ.ofFrac 29 220⟩,
  ⟨NQ.ofFrac 11 24, NQ.ofFrac 6 13, NQ.ofFrac 39 100, NQ.ofFrac 2 15⟩,
  ⟨NQ.ofFrac 6 13, NQ.ofFrac 13 28, NQ.ofFrac 39 100, NQ.ofFrac 7 52⟩,
  ⟨NQ.ofFrac 13 28, NQ.ofFrac 7 15, NQ.ofFrac 19 50, NQ.ofFrac 19 140⟩,
  ⟨NQ.ofFrac 7 15, NQ.ofFrac 117 250, NQ.ofFrac 19 50, NQ.ofFrac 41 300⟩,
  ⟨NQ.ofFrac 117 250, NQ.ofFrac 469 1000, NQ.ofFrac 19 50, NQ.ofFrac 343 2500⟩,
  ⟨NQ.ofFrac 469 1000, NQ.ofFrac 47 100, NQ.ofFrac 19 50, NQ.ofFrac 86 625⟩,
  ⟨NQ.ofFrac 47 100, NQ.ofFrac 4241 9000, NQ.ofFrac 37 100, NQ.ofFrac 41 300⟩,
  ⟨NQ.ofFrac 4241 9000, NQ.ofFrac 17 36, NQ.ofFrac 37 100, NQ.ofFrac 1241 9000⟩
]

/-- The conductor gates at order 9, in increasing cutoff order. -/
def gates9 : List Gate := [
  ⟨NQ.ofFrac 9 22, NQ.ofFrac 5 12, NQ.ofFrac 1 3, NQ.ofFrac 5 44⟩,
  ⟨NQ.ofFrac 5 12, NQ.ofFrac 17 40, NQ.ofFrac 1 3, NQ.ofFrac 7 60⟩,
  ⟨NQ.ofFrac 17 40, NQ.ofFrac 7 16, NQ.ofFrac 1 3, NQ.ofFrac 3 25⟩,
  ⟨NQ.ofFrac 7 16, NQ.ofFrac 11 25, NQ.ofFrac 1 3, NQ.ofFrac 1 8⟩,
  ⟨NQ.ofFrac 11 25, NQ.ofFrac 4 9, NQ.ofFrac 1 3, NQ.ofFrac 63 500⟩,
  ⟨NQ.ofFrac 4 9, NQ.ofFrac 9 20, NQ.ofFrac 1 3, NQ.ofFrac 23 180⟩,
  ⟨NQ.ofFrac 9 20, NQ.ofFrac 5 11, NQ.ofFrac 1 3, NQ.ofFrac 13 100⟩,
  ⟨NQ.ofFrac 5 11, NQ.ofFrac 11 24, NQ.ofFrac 1 3, NQ.ofFrac 29 220⟩,
  ⟨NQ.ofFrac 11 24, NQ.ofFrac 6 13, NQ.ofFrac 1 3, NQ.ofFrac 2 15⟩,
  ⟨NQ.ofFrac 6 13, NQ.ofFrac 13 28, NQ.ofFrac 1 3, NQ.ofFrac 7 52⟩,
  ⟨NQ.ofFrac 13 28, NQ.ofFrac 7 15, NQ.ofFrac 1 3, NQ.ofFrac 19 140⟩,
  ⟨NQ.ofFrac 7 15, NQ.ofFrac 117 250, NQ.ofFrac 1 3, NQ.ofFrac 41 300⟩,
  ⟨NQ.ofFrac 117 250, NQ.ofFrac 469 1000, NQ.ofFrac 1 3, NQ.ofFrac 343 2500⟩,
  ⟨NQ.ofFrac 469 1000, NQ.ofFrac 47 100, NQ.ofFrac 1 3, NQ.ofFrac 86 625⟩,
  ⟨NQ.ofFrac 47 100, NQ.ofFrac 4241 9000, NQ.ofFrac 1 3, NQ.ofFrac 41 300⟩,
  ⟨NQ.ofFrac 4241 9000, NQ.ofFrac 17 36, NQ.ofFrac 1 3, NQ.ofFrac 1241 9000⟩
]

/-- The conductor gates at order 11, in increasing cutoff order. -/
def gates11 : List Gate := [
  ⟨NQ.ofFrac 9 22, NQ.ofFrac 5 12, NQ.ofFrac 3 10, NQ.ofFrac 5 44⟩,
  ⟨NQ.ofFrac 5 12, NQ.ofFrac 17 40, NQ.ofFrac 3 10, NQ.ofFrac 7 60⟩,
  ⟨NQ.ofFrac 17 40, NQ.ofFrac 7 16, NQ.ofFrac 3 10, NQ.ofFrac 3 25⟩,
  ⟨NQ.ofFrac 7 16, NQ.ofFrac 11 25, NQ.ofFrac 3 10, NQ.ofFrac 1 8⟩,
  ⟨NQ.ofFrac 11 25, NQ.ofFrac 4 9, NQ.ofFrac 3 10, NQ.ofFrac 63 500⟩,
  ⟨NQ.ofFrac 4 9, NQ.ofFrac 9 20, NQ.ofFrac 3 10, NQ.ofFrac 23 180⟩,
  ⟨NQ.ofFrac 9 20, NQ.ofFrac 5 11, NQ.ofFrac 3 10, NQ.ofFrac 13 100⟩,
  ⟨NQ.ofFrac 5 11, NQ.ofFrac 11 24, NQ.ofFrac 3 10, NQ.ofFrac 29 220⟩,
  ⟨NQ.ofFrac 11 24, NQ.ofFrac 6 13, NQ.ofFrac 3 10, NQ.ofFrac 2 15⟩,
  ⟨NQ.ofFrac 6 13, NQ.ofFrac 13 28, NQ.ofFrac 3 10, NQ.ofFrac 7 52⟩,
  ⟨NQ.ofFrac 13 28, NQ.ofFrac 7 15, NQ.ofFrac 29 100, NQ.ofFrac 19 140⟩,
  ⟨NQ.ofFrac 7 15, NQ.ofFrac 117 250, NQ.ofFrac 7 25, NQ.ofFrac 41 300⟩,
  ⟨NQ.ofFrac 117 250, NQ.ofFrac 469 1000, NQ.ofFrac 7 25, NQ.ofFrac 343 2500⟩,
  ⟨NQ.ofFrac 469 1000, NQ.ofFrac 47 100, NQ.ofFrac 7 25, NQ.ofFrac 86 625⟩,
  ⟨NQ.ofFrac 47 100, NQ.ofFrac 4241 9000, NQ.ofFrac 13 50, NQ.ofFrac 41 300⟩,
  ⟨NQ.ofFrac 4241 9000, NQ.ofFrac 17 36, NQ.ofFrac 13 50, NQ.ofFrac 1241 9000⟩
]

/-- The conductor gates at order 13, in increasing cutoff order. -/
def gates13 : List Gate := [
  ⟨NQ.ofFrac 47 100, NQ.ofFrac 4241 9000, NQ.ofFrac 1 4, NQ.ofFrac 41 300⟩,
  ⟨NQ.ofFrac 4241 9000, NQ.ofFrac 17 36, NQ.ofFrac 1 4, NQ.ofFrac 1241 9000⟩
]

end Erdos361.Certificates.T1Conductor
