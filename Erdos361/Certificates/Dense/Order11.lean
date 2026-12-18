module

public import Erdos361.Certificates.Dense.Checker

/-!
# Dense-prefix supports of order 11

The 22 admissible supports of order 11 and target 1 with their
certificates, by number of labels. `decide +kernel` checks
each level's certificates and its growth to the next level.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.Dense

/-- The 1 supports of order 11 with 0 labels. -/
def level11_0 : List Cert := [
    ⟨[], 1, []⟩]

/-- The 7 supports of order 11 with 1 labels. -/
def level11_1 : List Cert := [
    ⟨[2], 1, []⟩,
    ⟨[3], 1, []⟩,
    ⟨[5], 1, []⟩,
    ⟨[7], 1, []⟩,
    ⟨[8], 1, []⟩,
    ⟨[9], 1, []⟩,
    ⟨[10], 1, []⟩]

/-- The 12 supports of order 11 with 2 labels. -/
def level11_2 : List Cert := [
    ⟨[2, 3], 1, []⟩,
    ⟨[2, 7], 3, [([2, 7, 7, 7], 1)]⟩,
    ⟨[2, 9], 1, []⟩,
    ⟨[3, 5], 1, []⟩,
    ⟨[3, 7], 1, []⟩,
    ⟨[3, 8], 1, []⟩,
    ⟨[5, 8], 3, [([5, 5, 5, 8], 1)]⟩,
    ⟨[5, 10], 4, [([5, 10, 10, 10, 10], 1)]⟩,
    ⟨[7, 10], 2, [([7, 7, 10, 10], 1)]⟩,
    ⟨[8, 9], 1, []⟩,
    ⟨[8, 10], 3, [([8, 8, 8, 10], 1)]⟩,
    ⟨[9, 10], 1, []⟩]

/-- The 2 supports of order 11 with 3 labels. -/
def level11_3 : List Cert := [
    ⟨[3, 5, 8], 3, [([5, 5, 5, 8], 1)]⟩,
    ⟨[8, 9, 10], 1, []⟩]

/-- Every certificate with 0 labels passes. -/
theorem level11_0_ok : level11_0.all (certOK 11 1) = true := by decide +kernel

/-- The supports with 0 labels grow to those with 1. -/
theorem level11_0_grow :
    Kernel.grow 11 1 (level11_0.map Cert.support) = level11_1.map Cert.support := by
  decide +kernel

/-- Every certificate with 1 labels passes. -/
theorem level11_1_ok : level11_1.all (certOK 11 1) = true := by decide +kernel

/-- The supports with 1 labels grow to those with 2. -/
theorem level11_1_grow :
    Kernel.grow 11 1 (level11_1.map Cert.support) = level11_2.map Cert.support := by
  decide +kernel

/-- Every certificate with 2 labels passes. -/
theorem level11_2_ok : level11_2.all (certOK 11 1) = true := by decide +kernel

/-- The supports with 2 labels grow to those with 3. -/
theorem level11_2_grow :
    Kernel.grow 11 1 (level11_2.map Cert.support) = level11_3.map Cert.support := by
  decide +kernel

/-- Every certificate with 3 labels passes. -/
theorem level11_3_ok : level11_3.all (certOK 11 1) = true := by decide +kernel

/-- The supports with 3 labels grow to those with 4. -/
theorem level11_3_grow :
    Kernel.grow 11 1 (level11_3.map Cert.support) = [] := by
  decide +kernel

/-- The supports of order 11, by number of labels. -/
def levels11 : ℕ → List Cert
  | 0 => level11_0
  | 1 => level11_1
  | 2 => level11_2
  | 3 => level11_3
  | _ => []

/-- Every certificate of order 11 passes. -/
theorem levels11_ok : ∀ k, (levels11 k).all (certOK 11 1) = true
  | 0 => level11_0_ok
  | 1 => level11_1_ok
  | 2 => level11_2_ok
  | 3 => level11_3_ok
  | _ + 4 => rfl

/-- Each level of order 11 grows to the next. -/
theorem levels11_grow : ∀ k, Kernel.grow 11 1 ((levels11 k).map Cert.support) =
    (levels11 (k + 1)).map Cert.support
  | 0 => level11_0_grow
  | 1 => level11_1_grow
  | 2 => level11_2_grow
  | 3 => level11_3_grow
  | _ + 4 => rfl
end Erdos361.Certificates.Dense
