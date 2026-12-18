module

public import Erdos361.Certificates.T6Order50.Checker

/-! # The two parity cases of the order-50 core enumeration -/

@[expose] public section

namespace Erdos361.Certificates.T6Order50

/-- Recover the even fiber as the complement of the reflected odd double. -/
def evenFromOdd (odd : List ℕ) : List ℕ :=
  let doubled := doubleBits odd
  (List.range 25).filter fun r => !readBit doubled ((35 - r) % 25)

/-- Lift the two fibers from their canonical residues modulo 25 to residues modulo 50. -/
def lift (even odd : List ℕ) : List ℕ :=
  (List.range 50).filter fun r => (if r % 2 = 0 then even else odd).contains (r % 25)

/-- The target is absent from the triple of the lifted core. -/
def OmitsTriple (core : List ℕ) : Prop :=
  ∀ x ∈ core, ∀ y ∈ core, ∀ z ∈ core, (x + y + z) % 50 ≠ 10

/-- Decide omission of the target from the triple. -/
def omitsTriple (core : List ℕ) : Bool :=
  core.all fun x => core.all fun y => core.all fun z => (x + y + z) % 50 != 10

/-- The computational omission test checks the triple-sum predicate. -/
theorem omitsTriple_iff (core : List ℕ) : omitsTriple core = true ↔ OmitsTriple core := by
  simp [omitsTriple, OmitsTriple, List.all_eq_true]

/-- The even fiber in the periodic case, with an extra zero-class point and one full class. -/
def periodicEven (zeroClassPoint fullClass : ℕ) : List ℕ :=
  (List.range 25).filter fun r => r == 0 || r == zeroClassPoint || r % 5 == fullClass

/-- The odd fiber in the periodic case, with two full classes. -/
def periodicOdd (firstClass secondClass : ℕ) : List ℕ :=
  (List.range 25).filter fun r => r % 5 == firstClass || r % 5 == secondClass

/-- The 160 candidate cores in the periodic case, before checking the target. -/
def periodicCandidates : List (List ℕ) :=
  (List.range' 1 4).flatMap fun z => (List.range' 1 4).flatMap fun c =>
    (List.range 5).flatMap fun a => (List.range' (a + 1) (4 - a)).map fun b =>
      lift (periodicEven (5 * z) c) (periodicOdd a b)

/-- Each choice of `1 ≤ z, c ≤ 4` and `a < b < 5` gives a member of `periodicCandidates`. -/
theorem mem_periodicCandidates {z c a b : ℕ} (hz : 1 ≤ z ∧ z ≤ 4) (hc : 1 ≤ c ∧ c ≤ 4)
    (hab : a < b) (hb : b < 5) :
    lift (periodicEven (5 * z) c) (periodicOdd a b) ∈ periodicCandidates := by
  simp only [periodicCandidates, List.mem_flatMap, List.mem_map]
  refine ⟨z, List.mem_range'_1.mpr (by omega), c, List.mem_range'_1.mpr (by omega),
    a, List.mem_range.mpr (by omega), b, List.mem_range'_1.mpr (by omega), rfl⟩

/-- The surviving cores from odd leaves and the periodic candidates. -/
def survivingCores (odds : List (List ℕ)) : List (List ℕ) :=
  ((odds.map fun odd => lift (evenFromOdd odd) odd) ++ periodicCandidates).filter omitsTriple

/-- A lift of an odd leaf survives if its triple omits the target. -/
theorem mem_survivingCores_of_odd {odd : List ℕ} {odds : List (List ℕ)} (ho : odd ∈ odds)
    (hm : OmitsTriple (lift (evenFromOdd odd) odd)) :
    lift (evenFromOdd odd) odd ∈ survivingCores odds := by
  exact List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_map.mpr ⟨odd, ho, rfl⟩),
    (omitsTriple_iff _).mpr hm⟩

/-- A periodic candidate survives if its triple omits the target. -/
theorem mem_survivingCores_of_periodic {core : List ℕ} (odds : List (List ℕ))
    (hc : core ∈ periodicCandidates) (hm : OmitsTriple core) : core ∈ survivingCores odds := by
  exact List.mem_filter.mpr ⟨List.mem_append_right _ hc, (omitsTriple_iff _).mpr hm⟩

end Erdos361.Certificates.T6Order50
