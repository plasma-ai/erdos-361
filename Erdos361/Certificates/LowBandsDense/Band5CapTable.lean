module

public import Erdos361.Certificates.LowBandsDense.Band5ShiftedScan
import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum

/-! # Packed individual caps for the Band 5 scan -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5ShiftedScan

open Kernel

/-- Seventeen bits suffice for any cap in the preliminary mass units. -/
def capBits : ℕ := 17

def capRadix : ℕ := 2 ^ capBits

def packCaps : List ℕ → ℕ
  | [] => 0
  | v :: vs => v + (packCaps vs <<< capBits)

def readCap (table i : ℕ) : ℕ := (table >>> (capBits * i)) % capRadix

private theorem readCap_pack {L : List ℕ} {i v : ℕ}
    (hL : ∀ x ∈ L, x < capRadix) (hi : L[i]? = some v) :
    readCap (packCaps L) i = v := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x L ih =>
    have hx := hL x List.mem_cons_self
    cases i with
    | zero =>
      have heq : x = v := by simpa using hi
      rw [readCap, Nat.mul_zero, Nat.shiftRight_zero, packCaps, Nat.shiftLeft_eq]
      change (x + packCaps L * capRadix) % capRadix = v
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx, heq]
    | succ i =>
      have hshift : packCaps (x :: L) >>> capBits = packCaps L := by
        rw [packCaps, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        change (x + packCaps L * capRadix) / capRadix = packCaps L
        rw [Nat.add_mul_div_right _ _ (by decide : 0 < capRadix), Nat.div_eq_of_lt hx, Nat.zero_add]
      rw [readCap, Nat.mul_succ, Nat.add_comm (capBits * i) capBits, Nat.shiftRight_add, hshift]
      exact ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) (by simpa using hi)

/-- Index zero is used when every multiple is occupied. -/
def spanFromIndex (h : ℕ) : ℕ :=
  if h = 0 then units else ceilDiv (units * (h - 1)) h

private theorem spanFromIndex_le (h : ℕ) : spanFromIndex h ≤ units := by
  by_cases hh : h = 0
  · simp [spanFromIndex, hh]
  rw [spanFromIndex, ite_eq_right hh, ceilDiv, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hh)]
  norm_num [units]
  omega

/-- The pure-word comparisons can only reduce the supplied span bound. -/
theorem upperFromSpan_le (d b r i span : ℕ) : upperFromSpan d b r i span ≤ span := by
  have hfold {α : Type} (L : List α) (f : ℕ → α → ℕ) (hf : ∀ n x, f n x ≤ n) (n : ℕ) :
      L.foldl f n ≤ n := by
    induction L generalizing n with
    | nil => exact le_rfl
    | cons x L ih => exact (ih (f n x)).trans (hf n x)
  unfold upperFromSpan
  apply hfold
  intro q h
  let next := if (h * i) % d == shiftedTarget d b r && i != 0 then
    min q (ceilDiv ((4 * h - 13) * units) (4 * h)) else q
  change (if 2 ≤ h ∧ h * i % d = b then min next (pureLevUpper span h) else next) ≤ q
  have hn : next ≤ q := by
    dsimp only [next]
    split
    · exact min_le_left _ _
    · exact le_rfl
  split
  · exact (min_le_left _ _).trans hn
  · exact hn

/-- The pure-word caps are shared across every support with the same marked label. -/
def capTable (d b r : ℕ) : ℕ :=
  packCaps ((List.range (d * (d + 1))).map fun k =>
    upperFromSpan d b r (k / (d + 1)) (spanFromIndex (k % (d + 1))))

private theorem read_capTable {d b r i h : ℕ} (hi : i < d) (hh : h ≤ d) :
    readCap (capTable d b r) (i * (d + 1) + h) = upperFromSpan d b r i (spanFromIndex h) := by
  let k := i * (d + 1) + h
  have hk : k < d * (d + 1) := by
    calc
      k < (i + 1) * (d + 1) := by dsimp only [k]; rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ d * (d + 1) := Nat.mul_le_mul_right _ (by omega)
  have hlt : h < d + 1 := by omega
  have hdiv : k / (d + 1) = i := by
    dsimp only [k]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hmod : k % (d + 1) = h := by
    dsimp only [k]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  unfold capTable
  apply readCap_pack
  · intro v hv
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hv
    exact (upperFromSpan_le _ _ _ _ _).trans_lt
      ((spanFromIndex_le (j % (d + 1))).trans_lt (by decide : units < capRadix))
  · change ((List.range (d * (d + 1))).map _)[k]? = _
    rw [List.getElem?_map, List.getElem?_range hk, Option.map_some, hdiv, hmod]

private theorem spanFromIndex_missing (d A i : ℕ) :
    let h := (missingMultiple d A i).getD 0
    h ≤ d ∧ spanFromIndex h = spanUpper d A i := by
  dsimp only
  cases hm : missingMultiple d A i with
  | none => simp [hm, spanFromIndex, spanUpper]
  | some h =>
    have hm_range := List.mem_range'_1.mp (List.mem_of_find?_eq_some hm)
    have hh : h ≠ 0 := by omega
    constructor
    · simpa only [hm, Option.getD_some] using (show h ≤ d by omega)
    · simp [hm, spanFromIndex, spanUpper, hh]

/-- An occupied zero label has no missing multiple. -/
def capIndex (d A i : ℕ) : ℕ :=
  if i == 0 && hit A 0 then 0 else (missingMultiple d A i).getD 0

private theorem capIndex_eq (d A i : ℕ) :
    capIndex d A i = (missingMultiple d A i).getD 0 := by
  by_cases hi : i = 0
  · subst i
    by_cases hA : hit A 0 = true
    · have hm : missingMultiple d A 0 = none := by
        unfold missingMultiple
        apply List.find?_eq_none.mpr
        intro x _
        simp [Nat.zero_mod, hA]
      simp [capIndex, hA, hm]
    · simp [capIndex, hA]
  · simp [capIndex, hi]

/-- Use the table for a normalized label and apply the support's self-pair bound. -/
def tableIndividualUpper (table d b r A triple i : ℕ) : ℕ :=
  if i < d then
    let h := capIndex d A i
    let cap := readCap table (i * (d + 1) + h)
    if hit triple (shiftedTarget d b i) then min cap (units / 2) else cap
  else individualUpper d b r A triple i

/-- With the checked table expression, the lookup computes the original cap. -/
theorem tableIndividualUpper_eq (d b r A triple : ℕ) :
    tableIndividualUpper (capTable d b r) d b r A triple = individualUpper d b r A triple := by
  funext i
  by_cases hi : i < d
  · obtain ⟨hh, hspan⟩ := spanFromIndex_missing d A i
    rw [tableIndividualUpper, ite_eq_left hi, individualUpper]
    dsimp only
    rw [capIndex_eq, read_capTable hi hh, hspan]
  · rw [tableIndividualUpper, ite_eq_right hi]

end Erdos361.Certificates.LowBandsDense.Band5ShiftedScan
