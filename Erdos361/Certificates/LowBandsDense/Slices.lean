module

public import Erdos361.Certificates.LowBandsDense.Checker

/-!
# Checks split into slices of LPs

A large order and target splits its LPs into consecutive slices, each checked in its own
declaration: `checkAll` on the LPs from `s` to `s + n` with that slice's certificates.
`check_of_slices` joins the slices: when the slices start at `0` and end at the number of LPs,
the whole check passes on the concatenated certificates.
-/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Kernel

/-- A passing check has one certificate list per LP. -/
theorem length_eq_of_checkAll {d b tn td cn cd : ℕ} :
    ∀ {ps : List (List ℕ × Option ℕ)} {cs : List (List Branch)},
      checkAll d b tn td cn cd ps cs = true → ps.length = cs.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [checkAll] at h
  | _ :: _, [], h => by simp [checkAll] at h
  | (E, c) :: ps, brs :: rest, h => by
    simp only [checkAll, Bool.and_eq_true] at h
    simp [length_eq_of_checkAll h.2]

/-- The check of concatenated LPs with concatenated certificates of matching lengths. -/
theorem checkAll_append {d b tn td cn cd : ℕ} :
    ∀ {ps : List (List ℕ × Option ℕ)} {cs : List (List Branch)} {qs : List (List ℕ × Option ℕ)}
      {rs : List (List Branch)}, checkAll d b tn td cn cd ps cs = true →
        checkAll d b tn td cn cd qs rs = true →
          checkAll d b tn td cn cd (ps ++ qs) (cs ++ rs) = true
  | [], [], _, _, _, h => h
  | [], _ :: _, _, _, h, _ => by simp [checkAll] at h
  | _ :: _, [], _, _, h, _ => by simp [checkAll] at h
  | (E, c) :: ps, brs :: rest, _, _, h, h' => by
    simp only [checkAll, Bool.and_eq_true] at h
    simp only [List.cons_append, checkAll, Bool.and_eq_true]
    exact ⟨h.1, checkAll_append h.2 h'⟩

/-- A slice from `s` of `n` LPs joined to the LPs from `s + n`. -/
theorem checkAll_drop_of_slice {d b tn td cn cd : ℕ} {ps : List (List ℕ × Option ℕ)}
    {s n : ℕ} {c rest : List (List Branch)}
    (h : checkAll d b tn td cn cd ((ps.drop s).take n) c = true)
    (h' : checkAll d b tn td cn cd (ps.drop (s + n)) rest = true) :
    checkAll d b tn td cn cd (ps.drop s) (c ++ rest) = true := by
  rw [← List.take_append_drop n (ps.drop s), List.drop_drop]
  exact checkAll_append h h'

/-- The LPs from their number on are checked with no certificates. -/
theorem checkAll_drop_length {d b tn td cn cd : ℕ} {ps : List (List ℕ × Option ℕ)} {N : ℕ}
    (hN : ps.length = N) : checkAll d b tn td cn cd (ps.drop N) [] = true := by
  rw [← hN, List.drop_length]
  rfl

/-- **Joined slices.** The check passes when the LPs from `0` pass. -/
theorem check_of_slices {d b k : ℕ} {top : Bool} {tn td cn cd : ℕ} {certs : List (List Branch)}
    (h : checkAll d b tn td cn cd ((problems d b k top).drop 0) certs = true) :
    check d b k top tn td cn cd certs = true := by
  rw [List.drop_zero] at h
  exact h

end Erdos361.Certificates.LowBandsDense.Kernel
