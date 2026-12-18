module

public import Erdos361.Certificates.LowBandsDense.Band5ScanCoverage
public import Erdos361.Certificates.LowBandsDense.Band5CapTable
import Erdos361.Certificates.Dense.Sound
import Erdos361.Certificates.LowBandsDense.TreeSound
import Mathlib.Data.List.Sort

/-!
# Incremental enumeration for the band-five shifted scan

The dense label is present at the root. A node carries the masks for one, two,
and three summands, and adds only increasing labels distinct from the dense
label. A target hit prunes the entire subtree. A passing check supplies the
same preliminary bound or recorded onset certificate as the levels scan.
-/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5FastEnumeration

open Band5ShiftedScan Kernel

/-- The reached residues after up to one, two, and three summands. -/
structure Masks where
  one : ℕ
  two : ℕ
  three : ℕ

/-- The shared enumeration, used to seed a subtree. -/
def masks (d : ℕ) (E : List ℕ) : Masks :=
  ⟨reach d E 1, reach d E 2, reach d E 3⟩

/-- A word newly available after adjoining `x` starts with `x`. -/
def adjoin (d x : ℕ) (R : Masks) : Masks :=
  let one := R.one ||| rotate d 1 x
  let two := R.two ||| rotate d one x
  let three := R.three ||| rotate d two x
  ⟨one, two, three⟩

/-- The positive label fixed before the search starts. -/
def markedSeed (r : ℕ) : List ℕ :=
  if r = 0 then [] else [r]

/-- Kernel-reducible insertion of the marked label into the ordered prefix. -/
def insertMarked (r : ℕ) : List ℕ → List ℕ
  | [] => [r]
  | x :: E => if r ≤ x then r :: x :: E else x :: insertMarked r E

private theorem insertMarked_eq_orderedInsert (r : ℕ) (E : List ℕ) :
    insertMarked r E = E.orderedInsert (· ≤ ·) r := by
  induction E with
  | nil => simp only [insertMarked, List.orderedInsert_nil]
  | cons x E ih => simp only [insertMarked, List.orderedInsert_cons, ih]

/-- Insert the dense label in its place in the increasing list of other labels. -/
def markedLabels (r : ℕ) (E : List ℕ) : List ℕ :=
  if r = 0 then E else insertMarked r E

/-- Constants shared by the subtrees of one order, target, and dense label. -/
structure Shift where
  order : ℕ
  target : ℕ
  marked : ℕ
  shifted : ℕ
  periods : List ℕ
  coarse : List ℕ
  survivors : List ℕ
  caps : ℕ

/-- The admissible period generators and coarse quotient orders. -/
def shift (d b r : ℕ) : Shift :=
  let periods := (List.range' 1 (d - 1)).filter fun e => d % e == 0
  ⟨d, b, r, shiftedTarget d b r, periods, periods.filter (fun e => b % e != 0),
    Band5Onset.survivorMasks d b r, capTable d b r⟩

/-- Compare the masses using the sum masks already carried by the enumeration. -/
def boundsOK (s : Shift) (E : List ℕ) (R : Masks) : Bool :=
  let A := 0 :: markedLabels s.marked E.reverse
  let budget := s.order * units / 8
  if Nat.ble (A.length * units) budget then true else
    let upper := tableIndividualUpper s.caps s.order s.target s.marked R.one R.three
    let total := (A.map upper).sum
    if Nat.ble total budget then true else
      if s.coarse.any (fun e => Nat.ble (coarseUpper s.order e A upper) budget) then true else
        let gain := fun i j => upper i + upper j -
          pairUpper s.order s.target s.marked R.one R.three i j (upper i) (upper j)
        matchingCovers gain A.length A (total - budget)

/-- The check at a node before extending it by another positive label. -/
def nodeOK (s : Shift) (E : List ℕ) (R : Masks) : Bool :=
  s.periods.any (fun e => Nat.beq (rotate s.order R.three e) R.three) ||
    s.survivors.contains R.one || boundsOK s E R

/-- Check a subtree from a reversed list of unmarked labels and its reached masks. -/
def visit (s : Shift) (next : ℕ) (E : List ℕ) (R : Masks) : ℕ → Bool
  | 0 => hit R.three s.shifted || nodeOK s E R
  | fuel + 1 =>
    hit R.three s.shifted ||
      (nodeOK s E R && (List.range' next (s.order - next)).all fun x =>
        Nat.beq x s.marked || visit s (x + 1) (x :: E) (adjoin s.order x R) fuel)

/-- A block of children, for checking large subtrees in separate declarations. -/
def childrenOK (s : Shift) (E : List ℕ) (R : Masks) (fuel start len : ℕ) : Bool :=
  (List.range' start len).all fun x =>
    Nat.beq x s.marked || visit s (x + 1) (x :: E) (adjoin s.order x R) fuel

/-- Passing blocks of consecutive children combine without rerunning either block. -/
theorem childrenOK_append {s : Shift} {E : List ℕ} {R : Masks} {fuel start m n : ℕ}
    (h₁ : childrenOK s E R fuel start m = true)
    (h₂ : childrenOK s E R fuel (start + m) n = true) :
    childrenOK s E R fuel start (m + n) = true := by
  rw [childrenOK, ← List.range'_append_1, List.all_append, Bool.and_eq_true]
  exact ⟨h₁, h₂⟩

/-- A passing node and all its children give a passing subtree. -/
theorem visit_of_children {s : Shift} {E : List ℕ} {R : Masks} {next fuel : ℕ}
    (h : nodeOK s E R = true) (hchildren : childrenOK s E R fuel next (s.order - next) = true) :
    visit s next E R (fuel + 1) = true := by
  simp only [visit, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨h, hchildren⟩

/-- Check extensions of a fixed increasing prefix of unmarked labels. -/
def checkPrefix (d b r : ℕ) (P : List ℕ) : Bool :=
  let E := P.reverse
  let initial := E ++ markedSeed r
  visit (shift d b r) (Dense.Kernel.next P) E (masks d initial) ((d - 2) / 3 - initial.length)

section Soundness

variable {d : ℕ} [NeZero d]

/-- Adjoining a label adds the words formed by prefixing it to a shorter word. -/
private theorem reach_cons {E : List ℕ} {x : ℕ} (hx : x < d) (hE : ∀ a ∈ E, a < d) (k : ℕ) :
    reach d (x :: E) (k + 1) = reach d E (k + 1) ||| rotate d (reach d (x :: E) k) x := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hR : ∀ a ∈ x :: E, a < d := by simpa using And.intro hx hE
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, testBit_rotate (low_reach hd _ _) hx]
  by_cases hj : j < d
  · rw [decide_eq_true hj, Bool.true_and]
    have hmod (s : ℕ) : s % d = (j + d - x) % d ↔ (x + s) % d = j := by
      rw [← Nat.mod_eq_of_lt hj, ← ZMod.natCast_eq_natCast_iff',
        ← ZMod.natCast_eq_natCast_iff']
      rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
        eq_sub_iff_add_eq, add_comm (s : ZMod d), Nat.mod_eq_of_lt hj]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, testBit_reach hd hR, testBit_reach hd hE, hj, true_and,
      Nat.mod_lt _ hd]
    constructor
    · rintro ⟨w, hw, hwR, hsum⟩
      by_cases hxw : x ∈ w
      · right
        have hp := List.perm_cons_erase hxw
        have hl := hp.length_eq
        have hs := hp.sum_eq
        refine ⟨w.erase x, by simp at hl; omega, fun a ha => hwR a (List.mem_of_mem_erase ha),
          (hmod _).mpr ?_⟩
        rw [List.sum_cons] at hs
        rwa [← hs]
      · exact Or.inl ⟨w, hw, fun a ha => (List.mem_cons.mp (hwR a ha)).resolve_left
          (fun h => hxw (h ▸ ha)), hsum⟩
    · rintro (⟨w, hw, hwE, hsum⟩ | ⟨w, hw, hwR, hsum⟩)
      · exact ⟨w, hw, fun a ha => List.mem_cons_of_mem _ (hwE a ha), hsum⟩
      · exact ⟨x :: w, by simp; omega, fun a ha => (List.mem_cons.mp ha).elim
          (fun h => h.symm ▸ List.mem_cons_self) (hwR a), by simpa using (hmod _).mp hsum⟩
  · have hzero (k' : ℕ) (L : List ℕ) : (reach d L k').testBit j = false :=
      Bool.eq_false_iff.mpr (fun h => hj (low_reach hd L k' j h))
    rw [hzero, hzero, decide_eq_false hj, Bool.false_and, Bool.false_or]

/-- The incremental masks agree with the masks computed directly from the extended support. -/
theorem adjoin_masks {x : ℕ} {E : List ℕ} (hx : x < d) (hE : ∀ a ∈ E, a < d) :
    adjoin d x (masks d E) = masks d (x :: E) := by
  unfold masks adjoin
  rw [reach_cons hx hE 2, reach_cons hx hE 1, reach_cons hx hE 0]
  rfl

private theorem reach_congr {E F : List ℕ} (hE : ∀ x ∈ E, x < d)
    (hmem : ∀ x, x ∈ E ↔ x ∈ F) (k : ℕ) : reach d E k = reach d F k := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hF : ∀ x ∈ F, x < d := fun x hx => hE x ((hmem x).mpr hx)
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Bool.eq_iff_iff, testBit_reach hd hE, testBit_reach hd hF]
  simp only [hmem]

/-- Appending an admissible increasing list follows a path of the checked subtree. -/
private theorem nodeOK_of_visit {s : Shift} (hs : s.order = d) {E Q : List ℕ}
    {next fuel : ℕ} (hE : ∀ x ∈ E ++ markedSeed s.marked, x < d)
    (hQ : ∀ x ∈ Q, next ≤ x ∧ x < d ∧ x ≠ s.marked)
    (hsort : Q.Pairwise (· < ·)) (hfuel : Q.length ≤ fuel)
    (hmiss : hit (reach d ((Q.reverse ++ E) ++ markedSeed s.marked) 3) s.shifted = false)
    (h : visit s next E (masks d (E ++ markedSeed s.marked)) fuel = true) :
    nodeOK s (Q.reverse ++ E) (masks d ((Q.reverse ++ E) ++ markedSeed s.marked)) = true := by
  induction Q generalizing E next fuel with
  | nil =>
    simp only [List.reverse_nil, List.nil_append] at hmiss ⊢
    cases fuel with
    | zero => simpa only [visit, masks, hmiss, Bool.false_or] using h
    | succ fuel =>
      simp only [visit, masks, hmiss, Bool.false_or, Bool.and_eq_true] at h
      exact h.1
  | cons x Q ih =>
    obtain ⟨hx₀, hx₁, hxr⟩ := hQ x List.mem_cons_self
    have hsub (a : ℕ) (ha : a ∈ E ++ markedSeed s.marked) :
        a ∈ ((x :: Q).reverse ++ E) ++ markedSeed s.marked := by
      rw [List.append_assoc]
      exact List.mem_append_right _ ha
    have hroot : hit (reach d (E ++ markedSeed s.marked) 3) s.shifted = false :=
      Bool.eq_false_iff.mpr fun hh => by
        have hm : hit (reach d (((x :: Q).reverse ++ E) ++ markedSeed s.marked) 3) s.shifted =
            true := testBit_reach_mono hsub 3 _ hh
        rw [hmiss] at hm
        contradiction
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      simp only [visit, show (masks d (E ++ markedSeed s.marked)).three =
        reach d (E ++ markedSeed s.marked) 3 from rfl, hroot, Bool.false_or,
        Bool.and_eq_true, List.all_eq_true] at h
      have hxmem : x ∈ List.range' next (s.order - next) :=
        List.mem_range'_1.mpr ⟨hx₀, by omega⟩
      have hchild := h.2 x hxmem
      have hmark : Nat.beq x s.marked = false := beq_eq_false_iff_ne.mpr hxr
      rw [hmark, Bool.false_or, hs, adjoin_masks hx₁ hE] at hchild
      have hreverse : (x :: Q).reverse ++ E = Q.reverse ++ x :: E := by
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [hreverse] at hmiss ⊢
      refine ih (E := x :: E) (next := x + 1) (fuel := fuel) ?_ ?_ (List.pairwise_cons.mp hsort).2
        (by simpa using hfuel) hmiss hchild
      · simpa using And.intro hx₁ hE
      · intro a ha
        exact ⟨(List.pairwise_cons.mp hsort).1 a ha, (hQ a (List.mem_cons_of_mem _ ha)).2⟩

private theorem period_test_of_aperiodic {d R : ℕ} (h : aperiodic d R = true) :
    ((List.range' 1 (d - 1)).filter fun e => d % e == 0).any
      (fun e => Nat.beq (rotate d R e) R) = false := by
  rw [List.any_eq_false]
  intro e he heq
  have hn := List.all_eq_true.mp h e (List.mem_filter.mp he).1
  simp [heq] at hn

private theorem coarse_test_eq (d b budget : ℕ) (A : List ℕ) (upper : ℕ → ℕ) :
    ((((List.range' 1 (d - 1)).filter fun e => d % e == 0).filter fun e => b % e != 0).any
      fun e => Nat.ble (coarseUpper d e A upper) budget) =
      (List.range' 1 (d - 1)).any (fun e => d % e == 0 && b % e != 0 &&
        decide (coarseUpper d e A upper ≤ budget)) := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_filter, Bool.and_eq_true, Nat.ble_eq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨e, ⟨⟨he, hd⟩, hb⟩, h⟩
    exact ⟨e, he, ⟨hd, hb⟩, h⟩
  · rintro ⟨e, he, ⟨hd, hb⟩, h⟩
    exact ⟨e, ⟨⟨he, hd⟩, hb⟩, h⟩

omit [NeZero d] in
private theorem boundsOK_eq (b r : ℕ) (E F : List ℕ)
    (h : markedLabels r E.reverse = F) (hMasks : ∀ k, reach d (E ++ markedSeed r) k = reach d F k) :
    boundsOK (shift d b r) E (masks d (E ++ markedSeed r)) = passesPreliminary d b r F := by
  have hm : masks d (E ++ markedSeed r) = masks d F := by simp only [masks, hMasks]
  rw [hm]
  unfold boundsOK passesPreliminary
  dsimp only [masks, shift]
  simp only [h, tableIndividualUpper_eq, coarse_test_eq, Nat.ble_eq]

/-- A checked prefix covers a physical support whose unmarked labels extend that prefix. -/
theorem passes_or_has_certificate_of_prefix {b : ℕ} {A : Finset (ZMod d)} {r : ZMod d}
    (hA : Support d 3 A) (hr : r ∈ A) (hmiss : ¬ WordSum A 3 ((b : ZMod d) - (r + r)))
    {P Q : List ℕ} (hPQ : (labelList A).erase r.val = P ++ Q)
    (hcheck : checkPrefix d b r.val P = true) :
    passesPreliminary d b r.val (labelList A) = true ∨
      reach d (labelList A) 1 ∈ Band5Onset.survivorMasks d b r.val := by
  let F := labelList A
  have hcases := List.mem_filter.mp (mem_shiftedCases_of_support hA hr hmiss)
  have hfilter : ((0 :: F).contains r.val &&
      !hit (reach d F 3) (shiftedTarget d b r.val) && aperiodic d (reach d F 3)) = true :=
    hcases.2
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfilter
  have hrange (x : ℕ) (hx : x ∈ F) := labelList_range hx
  have hsort : F.Pairwise (· < ·) := labelList_pairwise A
  have hrF : r.val ≠ 0 → r.val ∈ F := fun hr0 =>
    (List.mem_cons.mp (List.contains_iff_mem.mp hfilter.1.1)).resolve_left hr0
  have hmark : markedLabels r.val (P ++ Q) = F := by
    rw [← hPQ, markedLabels, insertMarked_eq_orderedInsert]
    split
    · rename_i hzero
      rw [hzero, List.erase_of_not_mem (fun hh => Nat.not_lt_zero 0 (hrange 0 hh).1)]
    · exact List.orderedInsert_erase _ _ (hrF ‹r.val ≠ 0›) (hsort.imp Nat.le_of_lt)
  have hall (x : ℕ) : x ∈ (Q.reverse ++ P.reverse) ++ markedSeed r.val ↔ x ∈ F := by
    rw [← hmark]
    by_cases hzero : r.val = 0
    · simp [markedSeed, markedLabels, hzero, or_comm]
    · simp only [markedSeed, markedLabels, hzero, ite_false, insertMarked_eq_orderedInsert,
        List.mem_append, List.mem_reverse, List.mem_singleton, List.mem_orderedInsert]
      tauto
  have hless (x : ℕ) (hx : x ∈ P ++ Q) : 0 < x ∧ x < d :=
    hrange x (List.mem_of_mem_erase (by rwa [hPQ]))
  have hsortPQ : (P ++ Q).Pairwise (· < ·) := hPQ ▸ hsort.sublist List.erase_sublist
  have hQ (x : ℕ) (hx : x ∈ Q) : Dense.Kernel.next P ≤ x ∧ x < d ∧ x ≠ r.val := by
    have hlt := hless x (List.mem_append_right _ hx)
    have hne : x ≠ r.val := by
      intro heq
      subst x
      exact hsort.nodup.not_mem_erase (by rw [hPQ]; exact List.mem_append_right _ hx)
    exact ⟨Dense.Kernel.next_le hlt.1 fun y hy => (List.pairwise_append.mp hsortPQ).2.2 y hy x hx,
      hlt.2, hne⟩
  have hprefix (x : ℕ) (hx : x ∈ P.reverse ++ markedSeed r.val) : x < d :=
    (hrange x ((hall x).mp (by rw [List.append_assoc]; exact List.mem_append_right _ hx))).2
  have hmasks (k : ℕ) : reach d ((Q.reverse ++ P.reverse) ++ markedSeed r.val) k = reach d F k :=
    reach_congr (fun x hx => (hrange x ((hall x).mp hx)).2) hall k
  have hsize := hA.card
  have hFlen : F.length + 1 = A.card := labelList_length hA.zero_mem
  have hFcap : F.length ≤ (d - 2) / 3 := by omega
  have hlen : F.length = Q.length + (P.reverse ++ markedSeed r.val).length := by
    have h := congrArg List.length hmark
    by_cases hzero : r.val = 0
    · simpa [markedLabels, markedSeed, hzero, Nat.add_comm] using h.symm
    · simp only [markedLabels, markedSeed, hzero, ite_false, insertMarked_eq_orderedInsert,
        List.orderedInsert_length, List.length_append, List.length_reverse, List.length_singleton] at h ⊢
      omega
  have hfuel : Q.length ≤ (d - 2) / 3 - (P.reverse ++ markedSeed r.val).length := by omega
  have hhit : hit (reach d ((Q.reverse ++ P.reverse) ++ markedSeed r.val) 3)
      (shift d b r.val).shifted = false := by
    simpa only [shift, hmasks] using hfilter.1.2
  have hnode := nodeOK_of_visit (d := d) (s := shift d b r.val) rfl hprefix hQ
    (List.pairwise_append.mp hsortPQ).2.1 hfuel hhit hcheck
  change nodeOK (shift d b r.val) (Q.reverse ++ P.reverse)
    (masks d ((Q.reverse ++ P.reverse) ++ markedSeed r.val)) = true at hnode
  have hperiod := period_test_of_aperiodic hfilter.2
  have hp : ((shift d b r.val).periods.any fun e =>
      Nat.beq (rotate (shift d b r.val).order
        (masks d ((Q.reverse ++ P.reverse) ++ markedSeed r.val)).three e) (masks d ((Q.reverse ++ P.reverse) ++ markedSeed r.val)).three) = false := by
    simpa only [shift, masks, hmasks] using hperiod
  have hb := boundsOK_eq (d := d) b r.val (Q.reverse ++ P.reverse) F
    (by simpa only [List.reverse_append, List.reverse_reverse] using hmark) hmasks
  rw [nodeOK, hp, Bool.false_or, Bool.or_eq_true, hb] at hnode
  exact hnode.elim (fun h => Or.inr (List.contains_iff_mem.mp (by
    simpa only [shift, masks, hmasks] using h))) Or.inl

/-- The fast root check gives the same alternatives as the levels-based certificate. -/
theorem passes_or_has_certificate_fast {b : ℕ} {A : Finset (ZMod d)} {r : ZMod d}
    (hA : Support d 3 A) (hr : r ∈ A) (hmiss : ¬ WordSum A 3 ((b : ZMod d) - (r + r)))
    (hcheck : checkPrefix d b r.val [] = true) :
    passesPreliminary d b r.val (labelList A) = true ∨
      reach d (labelList A) 1 ∈ Band5Onset.survivorMasks d b r.val :=
  passes_or_has_certificate_of_prefix hA hr hmiss rfl hcheck

end Soundness

end Erdos361.Certificates.LowBandsDense.Band5FastEnumeration
