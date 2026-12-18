module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Erdos361.Certificates.Order4.Data
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The small-order certificates for row 13 -/

@[expose] public section

open scoped BigOperators Pointwise

namespace Erdos361

open Certificates Certificates.Order4

/-- The three labels in a certified order-seven support, normalized to target six. -/
def row13_sevenSupport (i : Fin 4) : Finset (ZMod 7) :=
  {0, ((sevenData i).first : ZMod 7), ((sevenData i).second : ZMod 7)}

/-- The eligible nonzero labels and their hitting lengths for the target and reflected support. -/
def row13_sevenLabels (i : Fin 4) (j : Fin 3) : ZMod 7 × ℕ × ℕ :=
  let e := (sevenData i).entries j
  (e.label, e.target, e.tail)

/-- If the doubled support misses six, the corresponding pair of representatives passes the
admissibility check in the order-seven census. -/
private theorem admissible_of_not_mem_add {r t : ℕ} (hr : 0 < r) (hrt : r < t) (ht : t < 7)
    (h : (6 : ZMod 7) ∉ ({0, (r : ZMod 7), (t : ZMod 7)} : Finset (ZMod 7)) +
      {0, (r : ZMod 7), (t : ZMod 7)}) :
    admissible r t = true := by
  simp only [admissible, Bool.and_eq_true, Nat.blt_eq, hr, hrt, ht, true_and]
  apply List.all_eq_true.mpr
  intro x hx
  apply List.all_eq_true.mpr
  intro y hy
  simp only [Bool.not_eq_true']
  by_cases heq : (x + y) % 7 = 6
  · exfalso
    exact h (by
      apply Finset.mem_add.mpr
      have hmem (z : ℕ) (hz : z ∈ [0, r, t]) :
          (z : ZMod 7) ∈ ({0, (r : ZMod 7), (t : ZMod 7)} : Finset (ZMod 7)) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl <;> simp
      refine ⟨x, hmem x hx, y, hmem y hy, ?_⟩
      rw [← Nat.cast_add]
      exact (ZMod.natCast_eq_natCast_iff' (x + y) 6 7).mpr (by simpa using heq))
  · change Nat.beq ((x + y) % 7) 6 = false
    cases hb : Nat.beq ((x + y) % 7) 6
    · rfl
    · exact False.elim (heq (Nat.beq_eq.mp hb))

/-- Every saturated support of order seven is in the certified table. -/
theorem row13_sevenSupport_complete (C : Finset (ZMod 7)) (hzero : 0 ∈ C) (hcard : C.card = 3)
    (homit : (6 : ZMod 7) ∉ C + C) : ∃ i : Fin 4, C = row13_sevenSupport i := by
  classical
  have hc : (C.erase 0).card = 2 := by rw [Finset.card_erase_of_mem hzero, hcard]
  obtain ⟨x, y, hne, hxy⟩ := Finset.card_eq_two.mp hc
  have hx : x ≠ 0 := (Finset.mem_erase.mp (hxy ▸ (by simp : x ∈ {x, y}))).1
  have hy : y ≠ 0 := (Finset.mem_erase.mp (hxy ▸ (by simp : y ∈ {x, y}))).1
  have hC : C = {0, x, y} := by rw [← hxy, Finset.insert_erase hzero]
  have hsorted : ∃ r t : ZMod 7, r ≠ 0 ∧ r.val < t.val ∧ C = {0, r, t} := by
    rcases lt_trichotomy x.val y.val with hlt | heq | hgt
    · exact ⟨x, y, hx, hlt, hC⟩
    · exact absurd (ZMod.val_injective 7 heq) hne
    · exact ⟨y, x, hy, hgt, by rw [hC]; ext; simp [or_comm]⟩
  obtain ⟨r, t, hr0, hrt, hrC⟩ := hsorted
  have hr : 0 < r.val := by
    by_contra! hz
    apply hr0
    rw [← ZMod.natCast_zmod_val r, show r.val = 0 by omega, Nat.cast_zero]
  have ht := ZMod.val_lt t
  have hadm := admissible_of_not_mem_add hr hrt ht (by
    simpa only [ZMod.natCast_zmod_val, ← hrC] using homit)
  have hcov := (Bool.and_eq_true_iff.mp sevenData_ok).1
  have h := List.all_eq_true.mp (List.all_eq_true.mp hcov r.val (List.mem_range.mpr (hrt.trans ht)))
    t.val (List.mem_range.mpr ht)
  simp only [hadm, Bool.not_true, Bool.false_or, List.any_eq_true] at h
  obtain ⟨i, _, hi⟩ := h
  obtain ⟨hri, hti⟩ := Bool.and_eq_true_iff.mp hi
  simp only [Nat.beq_eq] at hri hti
  refine ⟨i, ?_⟩
  rw [hrC, row13_sevenSupport, hri, hti, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- Reduction of a natural residue preserves its image in the cyclic group. -/
private theorem cast_mod_seven (n : ℕ) : (((n % 7 : ℕ)) : ZMod 7) = n :=
  (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_modEq n 7)

/-- The Nat reflection used by the checker agrees with reflection in the cyclic group. -/
private theorem cast_reflect (n : ℕ) : (reflect n : ZMod 7) = 6 - (n : ZMod 7) := by
  have hm : n % 7 ≤ 13 := (Nat.mod_lt n (by decide)).le.trans (by decide)
  change ((((13 - n % 7) % 7 : ℕ)) : ZMod 7) = 6 - (n : ZMod 7)
  rw [cast_mod_seven, Nat.cast_sub hm, cast_mod_seven]
  congr 1

/-- Certification of the eligible labels and their hitting lengths. -/
theorem row13_sevenLabels_spec : ∀ k : Fin 4,
    (∀ r : ZMod 7, (r ≠ 0 ∧ 6 - r ∉ row13_sevenSupport k) ↔
      ∃ i : Fin 3, (row13_sevenLabels k i).1 = r) ∧
    ∀ i : Fin 3, let (r, h, j) := row13_sevenLabels k i
      (h : ZMod 7) * r = 6 ∧ 6 - (j : ZMod 7) * r ∈ row13_sevenSupport k ∧
        0 < h ∧ 0 < j ∧ ((h = 2 ∧ j = 2) ∨ 4 * j ≤ 3 * h) := by
  intro k
  let C := sevenData k
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp sevenData_ok).2 k (List.mem_finRange k)
  change supportOK C = true at h
  obtain ⟨ha, hc, he⟩ := (by simpa only [supportOK, Bool.and_eq_true, and_assoc] using h :
    admissible C.first C.second = true ∧
      (List.range 7).all (fun r => Bool.beq (eligible C r)
        ((List.finRange 3).any fun i => Nat.beq (C.entries i).label r)) = true ∧
      (List.finRange 3).all (fun i => entryOK C (C.entries i)) = true)
  have hbounds : C.first < 7 ∧ C.second < 7 := by
    simp only [admissible, Bool.and_eq_true, Nat.blt_eq] at ha
    exact ⟨by omega, by tauto⟩
  have hmod_eq {r t : ℕ} (hr : r < 7) (ht : t < 7) : ((r : ZMod 7) = t) ↔ r = t := by
    constructor
    · intro hrt
      simpa only [ZMod.val_natCast_of_lt hr, ZMod.val_natCast_of_lt ht] using congrArg ZMod.val hrt
    · exact fun hrt => congrArg (fun n : ℕ => (n : ZMod 7)) hrt
  have hmem {r : ℕ} (hr : r < 7) : (r : ZMod 7) ∈ row13_sevenSupport k ↔ r ∈ C.labels := by
    change (r : ZMod 7) ∈ ({0, (C.first : ZMod 7), (C.second : ZMod 7)} : Finset (ZMod 7)) ↔
      r ∈ C.labels
    simp only [Finset.mem_insert, Finset.mem_singleton, ← Nat.cast_zero (R := ZMod 7),
      hmod_eq hr (by decide : 0 < 7), hmod_eq hr hbounds.1, hmod_eq hr hbounds.2,
      Support.labels, List.mem_cons, List.not_mem_nil, or_false]
  have hentry (i : Fin 3) : entryOK C (C.entries i) = true :=
    List.all_eq_true.mp he i (List.mem_finRange i)
  have hlabel (i : Fin 3) : (C.entries i).label < 7 := by
    have hi := hentry i
    simp only [entryOK, Bool.and_eq_true, Nat.blt_eq] at hi
    tauto
  constructor
  · intro r
    have hr := ZMod.val_lt r
    have hh := List.all_eq_true.mp hc r.val (List.mem_range.mpr hr)
    have heq : eligible C r.val = ((List.finRange 3).any fun i => Nat.beq (C.entries i).label r.val) :=
      eq_of_beq hh
    rw [← ZMod.natCast_zmod_val r]
    have hrefl : reflect r.val < 7 := Nat.mod_lt _ (by decide)
    rw [← cast_reflect, hmem hrefl]
    have hzero : (r.val : ZMod 7) ≠ 0 ↔ r.val ≠ 0 := by
      simpa only [Nat.cast_zero] using not_congr (hmod_eq (t := 0) hr (by decide))
    rw [hzero]
    have he : eligible C r.val = true ↔ r.val ≠ 0 ∧ reflect r.val ∉ C.labels := by
      simp [eligible, Nat.blt_eq, Nat.pos_iff_ne_zero]
    rw [← he, heq, List.any_eq_true]
    simp only [List.mem_finRange, true_and, Nat.beq_eq, row13_sevenLabels]
    exact exists_congr fun i => (hmod_eq (hlabel i) hr).symm
  · intro i
    let x := C.entries i
    have hi : entryOK C x = true := hentry i
    simp only [entryOK, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq,
      Nat.ble_eq, List.contains_iff_mem, and_assoc] at hi
    obtain ⟨hh, hk, _, htarget, htail, hratio⟩ := hi
    change (x.target : ZMod 7) * (x.label : ZMod 7) = 6 ∧
      6 - (x.tail : ZMod 7) * (x.label : ZMod 7) ∈ row13_sevenSupport k ∧
      0 < x.target ∧ 0 < x.tail ∧ ((x.target = 2 ∧ x.tail = 2) ∨ 4 * x.tail ≤ 3 * x.target)
    refine ⟨?_, ?_, hh, hk, hratio⟩
    · change (x.target * x.label) % 7 = 6 at htarget
      rw [← Nat.cast_mul, ← cast_mod_seven (x.target * x.label), htarget]
      norm_num
    · rw [← Nat.cast_mul, ← cast_reflect, hmem (r := reflect (x.tail * x.label))
        (Nat.mod_lt _ (by decide))]
      exact htail

/-- The checked entries of each order-seven support have different labels. -/
theorem row13_sevenLabels_injective (k : Fin 4) :
    Function.Injective (fun i => (row13_sevenLabels k i).1) := by
  have hs := List.all_eq_true.mp (Bool.and_eq_true_iff.mp sevenData_ok).2 k (List.mem_finRange k)
  have hl (i : Fin 3) : ((sevenData k).entries i).label < 7 := by
    have hi := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hs).2 i (List.mem_finRange i)
    simp only [entryOK, Bool.and_eq_true, Nat.blt_eq] at hi
    tauto
  intro i j hij
  have hv := congrArg ZMod.val hij
  change (((sevenData k).entries i).label : ZMod 7).val =
    (((sevenData k).entries j).label : ZMod 7).val at hv
  rw [ZMod.val_natCast_of_lt (hl i), ZMod.val_natCast_of_lt (hl j)] at hv
  have hk := List.all_eq_true.mp sevenDistinct_ok k (List.mem_finRange k)
  have hi := List.all_eq_true.mp hk i (List.mem_finRange i)
  have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
  apply Fin.ext
  simpa [hv, Nat.beq_eq] using hj

/-- A passing late-pair check gives the corresponding complementary label in the support. -/
private theorem latePair_sound {k : Fin 4} {i j : Fin 3}
    (h : latePairOK (sevenData k) i j = true) :
    6 - ((row13_sevenLabels k i).1 + (row13_sevenLabels k j).1) ∈ row13_sevenSupport k := by
  let C := sevenData k
  let r := (C.entries i).label + (C.entries j).label
  have hr : reflect r ∈ C.labels := List.contains_iff_mem.mp h
  change 6 - (((C.entries i).label : ZMod 7) + ((C.entries j).label : ZMod 7)) ∈ _
  rw [← Nat.cast_add, ← cast_reflect]
  change (reflect r : ZMod 7) ∈ ({0, (C.first : ZMod 7), (C.second : ZMod 7)} : Finset (ZMod 7))
  simp only [Support.labels, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr | hr <;> simp [hr]

/-- The two late pairs in the quarter bound have a complementary support label. -/
theorem row13_sevenLabels_late_pair :
    6 - ((row13_sevenLabels 1 0).1 + (row13_sevenLabels 1 2).1) ∈ row13_sevenSupport 1 ∧
    6 - ((row13_sevenLabels 3 1).1 + (row13_sevenLabels 3 2).1) ∈ row13_sevenSupport 3 := by
  obtain ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp sevenLate_ok
  exact ⟨latePair_sound h1, latePair_sound h3⟩

/-- At order nine the only quotient order that can miss a multiple of thirty is nine. -/
theorem row13_orderNine_divisor {d : ℕ} (hd : d ∣ 9) (hmiss : ¬ d ∣ 30) : d = 9 := by
  have h : d ≤ 9 := Nat.le_of_dvd (by decide) hd
  interval_cases d <;> simp_all

/-- The five order-nine rank counts are controlled by the individual lengths five and
three and the pairs of ranks summing to five. -/
theorem row13_orderNine_bound {s a ℓ p : ℝ} {m : ℕ} (z : ℕ → ℝ) (hs0 : 1 / 3 ≤ s)
    (hs1 : s ≤ 2 / 5) (ha : 0 ≤ a) (hℓ : 1 - s - a / 2 ≤ ℓ) (hm : m ≤ 4)
    (hcount : 9 * p ≤ ((m : ℝ) + 1) * s - a - ∑ j ∈ Finset.Icc 1 m, z j)
    (h₁ : 1 ≤ m → ℓ ≤ 5 * z 1) (h₂ : 2 ≤ m → ℓ ≤ 3 * z 2)
    (h₁₄ : 4 ≤ m → ℓ ≤ z 1 + z 4) (h₂₃ : 3 ≤ m → ℓ ≤ z 2 + z 3) :
    p ≤ s / 4 := by
  have h := RankHigh.checkList_sound nineData_ok (c := s)
    (by norm_num [NQ.val, NQ.den]; exact hs0) (by norm_num [NQ.val, NQ.den]; exact hs1)
  norm_num [nineData, RankHigh.Gate.Holds, NQ.val, NQ.den] at h
  rcases h with ⟨h0, h1, h2, h3, h4⟩
  have r₀ : Finset.Icc 1 0 = (∅ : Finset ℕ) := by decide
  have r₁ : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  have r₂ : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have r₃ : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  have r₄ : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  interval_cases m <;> norm_num [r₀, r₁, r₂, r₃, r₄, Finset.sum_insert]
    at hcount h₁ h₂ h₁₄ h₂₃
  · linarith only [hcount, ha, h0]
  · linarith only [hcount, ha, hℓ, h₁, h1]
  · linarith only [hcount, ha, hℓ, h₁, h₂, h2]
  · linarith only [hcount, ha, hℓ, h₁, h₂₃, h3]
  · linarith only [hcount, ha, hℓ, h₁₄, h₂₃, h4]

end Erdos361
