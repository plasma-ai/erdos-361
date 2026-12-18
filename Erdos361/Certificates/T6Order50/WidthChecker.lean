module

public import Erdos361.Certificates.Kernel
public import Erdos361.Certificates.T6Order50.Widths
import Mathlib.Tactic.NormNum

/-! # Nonnegative-rational kernel checker for the order-50 widths -/

@[expose] public section

namespace Erdos361.Certificates.T6Order50

/-- Kernel value of the cutoff. -/
def cutoffNQ : NQ := NQ.ofFrac 921 3080

/-- Kernel value of the minimum. -/
def minimumNQ : NQ := NQ.ofFrac 414127999 32541250000

/-- Kernel value of the first tail height. -/
def firstHeightNQ : NQ := NQ.ofFrac 305948484047 976237500000

/-- Kernel tail-height lookup. -/
def tailNQ (core doubled tripled : List ℕ) (r : ℕ) : NQ :=
  if core.contains r then firstHeightNQ else
  if doubled.contains r then NQ.nsmul 2 firstHeightNQ else
  if tripled.contains r then NQ.nsmul 3 firstHeightNQ else NQ.ofNat 3

/-- Kernel maximum of the onset bounds from a list of exponents. -/
def floorNQ (core doubled tripled : List ℕ) (r : ℕ) (exponents : List ℕ) (initial : NQ) : NQ :=
  exponents.foldl (fun best h =>
    NQ.max best (NQ.divNat (NQ.tsub (NQ.ofNat 1) (tailNQ core doubled tripled
      (complement (h * r)))) h)) initial

/-- Kernel cap at an eligible residue. -/
def eligibleCapNQ (core doubled tripled : List ℕ) (r : ℕ) : NQ :=
  let exponents := List.range' 1 50
  let floor := floorNQ core doubled tripled r exponents minimumNQ
  let packing := NQ.tsub cutoffNQ floor
  match exponents.find? (fun h => h * r % 50 == 10) with
  | none => packing
  | some h =>
    let center := NQ.divNat (NQ.ofNat 1) h
    NQ.min packing (NQ.max (NQ.tsub cutoffNQ center) (NQ.tsub center floor))

/-- Kernel cap at a zero, excluded or eligible residue. -/
def widthCapNQ (core doubled tripled : List ℕ) (r : ℕ) : NQ :=
  if r = 0 then NQ.tsub cutoffNQ minimumNQ else
  if doubled.contains (complement r) then NQ.ofNat 0 else eligibleCapNQ core doubled tripled r

/-- Kernel sum of nonnegative rational values. -/
def sumNQ : List NQ → NQ
  | [] => NQ.ofNat 0
  | a :: rest => NQ.add a (sumNQ rest)

/-- Kernel calculation of the normalized individual-width bound. -/
def directWidthNQ (core : List ℕ) : NQ :=
  let doubled := sums core core
  let tripled := sums core doubled
  NQ.divNat (sumNQ ((List.range 50).map (widthCapNQ core doubled tripled))) 50

/-- Check a positive denominator and equality of the computed and claimed widths. -/
def exactWidthOK (core : List ℕ) (numerator denominator : ℕ) : Bool :=
  let computed := directWidthNQ core
  let claimed := NQ.ofFrac numerator denominator
  (Nat.blt 0 denominator && NQ.le computed claimed) && NQ.le claimed computed

private theorem val_cutoffNQ : cutoffNQ.val = cutoff := by
  norm_num [cutoffNQ, cutoff, NQ.ofFrac, NQ.val, NQ.den]

private theorem val_minimumNQ : minimumNQ.val = minimum := by
  norm_num [minimumNQ, minimum, NQ.ofFrac, NQ.val, NQ.den]

private theorem val_firstHeightNQ : firstHeightNQ.val = firstHeight := by
  norm_num [firstHeightNQ, firstHeight, NQ.ofFrac, NQ.val, NQ.den]

private theorem val_tailNQ (core doubled tripled : List ℕ) (r : ℕ) :
    (tailNQ core doubled tripled r).val = tailHeight core doubled tripled r := by
  unfold tailNQ tailHeight
  split_ifs <;> simp [val_firstHeightNQ, NQ.val_nsmul, NQ.val_ofNat]

private theorem val_floorNQ (core doubled tripled : List ℕ) (r : ℕ) (exponents : List ℕ)
    (initial : NQ) : (floorNQ core doubled tripled r exponents initial).val =
    exponents.foldl (fun best h => max best ((1 - tailHeight core doubled tripled
      (complement (h * r))) / h)) initial.val := by
  induction exponents generalizing initial with
  | nil => rfl
  | cons h rest ih =>
    unfold floorNQ
    simp only [List.foldl_cons]
    rw [← floorNQ, ih]
    congr 1
    rw [NQ.val_max, NQ.val_divNat, NQ.val_tsub, NQ.val_ofNat, val_tailNQ, Nat.cast_one,
      ← max_div_div_right (by positivity : (0 : ℚ) ≤ h), zero_div, ← max_assoc]
    apply max_eq_left
    exact initial.val_nonneg.trans (le_max_left _ _)

private theorem val_eligibleCapNQ (core doubled tripled : List ℕ) (r : ℕ) :
    (eligibleCapNQ core doubled tripled r).val = eligibleCap core doubled tripled r := by
  unfold eligibleCapNQ eligibleCap
  dsimp only
  cases (List.range' 1 50).find? (fun h => h * r % 50 == 10) <;>
    simp only [NQ.val_max, NQ.val_min, NQ.val_tsub, NQ.val_divNat,
    NQ.val_ofNat, val_floorNQ, val_cutoffNQ, val_minimumNQ, Nat.cast_one]
  · exact max_comm _ _
  · rw [max_min_distrib_left]
    simp [max_assoc, max_left_comm, max_comm]

private theorem val_widthCapNQ (core doubled tripled : List ℕ) (r : ℕ) :
    (widthCapNQ core doubled tripled r).val = widthCap core doubled tripled r := by
  unfold widthCapNQ widthCap
  split_ifs
  · rw [NQ.val_tsub, val_cutoffNQ, val_minimumNQ]
    exact max_eq_left (by norm_num [cutoff, minimum])
  · simp [NQ.val_ofNat]
  · exact val_eligibleCapNQ core doubled tripled r

private theorem val_sumNQ (values : List NQ) : (sumNQ values).val = (values.map NQ.val).sum := by
  induction values with
  | nil => simp [sumNQ, NQ.val_ofNat]
  | cons a rest ih => simp [sumNQ, NQ.val_add, ih]

/-- The nonnegative-rational checker computes the individual-width formula. -/
theorem val_directWidthNQ (core : List ℕ) : (directWidthNQ core).val = directWidth core := by
  simp [directWidthNQ, directWidth, NQ.val_divNat, val_sumNQ, List.map_map,
    Function.comp_def, val_widthCapNQ]

/-- Passing the equality checker gives the exact normalized width over `ℚ`. -/
theorem exactWidthOK_sound {core : List ℕ} {numerator denominator : ℕ}
    (h : exactWidthOK core numerator denominator = true) :
    directWidth core = numerator / denominator := by
  simp only [exactWidthOK, Bool.and_eq_true, Nat.blt_eq, NQ.le_iff, val_directWidthNQ] at h
  have he := le_antisymm h.1.2 h.2
  rwa [NQ.val_ofFrac numerator h.1.1] at he

end Erdos361.Certificates.T6Order50
