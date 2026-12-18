module

public import Erdos361.Certificates.LowBandsDense.Slices

/-!
# Checks split by levels and parents

The supports of an order and target are enumerated by levels: level `j` holds the supports of
`j` labels, the children of level `j - 1`. A check whose enumeration is too large for one
declaration splits by level, and a large level splits further into chunks of its parents in the
previous level. Each piece checks the LPs `lps` of its own supports, so no declaration evaluates
the supports of another piece. `checkAll_supports_succ` joins the levels in order,
`checkAll_supports_past` closes the levels past the size bound, which are empty, and
`checkAll_parents_slice` joins the chunks of a level.
-/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Kernel

open Dense.Kernel (next)

/-- The LPs of a list of supports, as in `problems`. -/
def lps (d b k : ℕ) (top : Bool) (L : List (List ℕ)) : List (List ℕ × Option ℕ) :=
  L.flatMap fun E =>
    let R := reach d E k
    cond (aperiodic d R) ((shifts d b top E R).map fun c => (E, c)) []

/-- The supports of `j` labels: the empty support, then the children of the previous level. -/
def level (d b k : ℕ) (top : Bool) : ℕ → List (List ℕ)
  | 0 => [[]]
  | j + 1 => (level d b k top j).flatMap (children d b k top)

variable {d b k : ℕ} {top : Bool} {tn td cn cd : ℕ}

/-- A level is the children of the previous level. -/
theorem level_succ (j : ℕ) :
    level d b k top (j + 1) = (level d b k top j).flatMap (children d b k top) := by
  rfl

/-- The supports from a list: the list, then the supports from its children. -/
theorem supports_succ (fuel : ℕ) (L : List (List ℕ)) :
    supports d b k top (fuel + 1) L = L ++ supports d b k top fuel (L.flatMap (children d b k top)) :=
  rfl

/-- The LPs of concatenated supports. -/
theorem lps_append (L L' : List (List ℕ)) :
    lps d b k top (L ++ L') = lps d b k top L ++ lps d b k top L' :=
  List.flatMap_append

/-- The checks of two lists of supports give the check of their concatenation. -/
theorem checkAll_lps_append {L L' : List (List ℕ)} {c c' : List (List Branch)}
    (h : checkAll d b tn td cn cd (lps d b k top L) c = true)
    (h' : checkAll d b tn td cn cd (lps d b k top L') c' = true) :
    checkAll d b tn td cn cd (lps d b k top (L ++ L')) (c ++ c') = true := by
  rw [lps_append]
  exact checkAll_append h h'

/-- A support of level `j` has `j` labels. -/
theorem length_of_mem_level : ∀ {j : ℕ} {E : List ℕ}, E ∈ level d b k top j → E.length = j
  | 0, E, h => by
    simp only [level, List.mem_singleton] at h
    simp [h]
  | j + 1, E, h => by
    simp only [level_succ, List.mem_flatMap] at h
    obtain ⟨E', hE', hE⟩ := h
    simp only [children, List.mem_filterMap] at hE
    obtain ⟨r, -, hr⟩ := hE
    cases hok : extendsOK d b k top E' r <;> simp only [hok, Bool.cond_false, Bool.cond_true,
      reduceCtorEq, Option.some.injEq] at hr
    rw [← hr, List.length_append, length_of_mem_level hE']
    rfl

/-- A support past the size bound has no children. -/
theorem children_eq_nil {E : List ℕ} (hE : d < k * (E.length + 1) + 2) :
    children d b k top E = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun r _ => ?_
  have hble : Nat.ble (Nat.add (Nat.mul k (Nat.succ E.length)) 2) d = false := by
    rw [Bool.eq_false_iff, Ne, Nat.ble_eq]
    show ¬ k * (E.length + 1) + 2 ≤ d
    omega
  have hok : extendsOK d b k top E r = false := by
    unfold extendsOK
    rw [hble, Bool.false_and]
  rw [hok]
  rfl

/-- The levels past the size bound are empty. -/
theorem level_eq_nil {j : ℕ} (hj : d < k * (j + 1) + 2) : level d b k top (j + 1) = [] := by
  rw [level_succ]
  exact List.flatMap_eq_nil_iff.mpr fun E hE => children_eq_nil (by rwa [length_of_mem_level hE])

/-- No levels have no supports. -/
theorem supports_nil : ∀ fuel : ℕ, supports d b k top fuel [] = []
  | 0 => rfl
  | fuel + 1 => supports_nil fuel

/-- **A level and the levels after it.** -/
theorem checkAll_supports_succ {j fuel : ℕ} {c rest : List (List Branch)}
    (h : checkAll d b tn td cn cd (lps d b k top (level d b k top j)) c = true)
    (h' : checkAll d b tn td cn cd
      (lps d b k top (supports d b k top fuel (level d b k top (j + 1)))) rest = true) :
    checkAll d b tn td cn cd
      (lps d b k top (supports d b k top (fuel + 1) (level d b k top j))) (c ++ rest) = true := by
  rw [level_succ] at h'
  rw [supports_succ]
  exact checkAll_lps_append h h'

/-- **The levels past the size bound** have no LPs. -/
theorem checkAll_supports_past {j fuel : ℕ} (hj : d < k * (j + 1) + 2) :
    checkAll d b tn td cn cd
      (lps d b k top (supports d b k top fuel (level d b k top (j + 1)))) [] = true := by
  rw [level_eq_nil hj, supports_nil]
  rfl

/-- **Joined levels.** The check passes when the levels from `0` pass. -/
theorem check_of_levels {certs : List (List Branch)}
    (h : checkAll d b tn td cn cd
      (lps d b k top (supports d b k top d (level d b k top 0))) certs = true) :
    check d b k top tn td cn cd certs = true :=
  h

/-- **A chunk of parents** of a level joined to the parents after it. -/
theorem checkAll_parents_slice {j s n : ℕ} {c rest : List (List Branch)}
    (h : checkAll d b tn td cn cd
      (lps d b k top ((((level d b k top j).drop s).take n).flatMap (children d b k top))) c =
        true)
    (h' : checkAll d b tn td cn cd
      (lps d b k top (((level d b k top j).drop (s + n)).flatMap (children d b k top))) rest =
        true) :
    checkAll d b tn td cn cd
      (lps d b k top (((level d b k top j).drop s).flatMap (children d b k top))) (c ++ rest) =
        true := by
  rw [← List.take_append_drop n ((level d b k top j).drop s), List.drop_drop, List.flatMap_append]
  exact checkAll_lps_append h h'

/-- The parents from their number on have no children. -/
theorem checkAll_parents_length {j N : ℕ} (hN : (level d b k top j).length = N) :
    checkAll d b tn td cn cd
      (lps d b k top (((level d b k top j).drop N).flatMap (children d b k top))) [] = true := by
  rw [← hN, List.drop_length]
  rfl

/-- **A level from its parents.** The level passes when the children of its parents from `0`
pass. -/
theorem checkAll_level_of_parents {j : ℕ} {c : List (List Branch)}
    (h : checkAll d b tn td cn cd
      (lps d b k top (((level d b k top j).drop 0).flatMap (children d b k top))) c = true) :
    checkAll d b tn td cn cd (lps d b k top (level d b k top (j + 1))) c = true := by
  rw [List.drop_zero] at h
  rw [level_succ]
  exact h

/-- **Slices of the LPs of a list of supports.** The list passes when its LPs from `0` pass. -/
theorem checkAll_of_drop_zero {ps : List (List ℕ × Option ℕ)} {c : List (List Branch)}
    (h : checkAll d b tn td cn cd (ps.drop 0) c = true) : checkAll d b tn td cn cd ps c = true := by
  rw [List.drop_zero] at h
  exact h

end Erdos361.Certificates.LowBandsDense.Kernel
