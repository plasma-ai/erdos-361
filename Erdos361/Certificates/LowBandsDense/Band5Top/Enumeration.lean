module

public import Erdos361.Certificates.LowBandsDense.Band5Top.Checker
public import Erdos361.Certificates.LowBandsDense.TreeSound

/-!
# Coverage of the band-five scan

The five masks carried by the scan agree with the shared sumset computation.
A checked subtree contains every extension by increasing labels within the
size bound whose sums miss the target.
-/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Top

open Kernel

variable {d b : ℕ} [NeZero d]

/-- Adjoining a label adds the words formed by prefixing it to a shorter word. -/
private theorem reach_cons {E : List ℕ} {r : ℕ} (hr : r < d) (hE : ∀ a ∈ E, a < d) (k : ℕ) :
    reach d (r :: E) (k + 1) = reach d E (k + 1) ||| rotate d (reach d (r :: E) k) r := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hR : ∀ a ∈ r :: E, a < d := by simpa using And.intro hr hE
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, testBit_rotate (low_reach hd _ _) hr]
  by_cases hj : j < d
  · rw [decide_eq_true hj, Bool.true_and]
    have hmod (s : ℕ) : s % d = (j + d - r) % d ↔ (r + s) % d = j := by
      rw [← Nat.mod_eq_of_lt hj, ← ZMod.natCast_eq_natCast_iff',
        ← ZMod.natCast_eq_natCast_iff']
      rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
        eq_sub_iff_add_eq, add_comm (s : ZMod d), Nat.mod_eq_of_lt hj]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, testBit_reach hd hR, testBit_reach hd hE, hj, true_and,
      Nat.mod_lt _ hd]
    constructor
    · rintro ⟨w, hw, hwR, hsum⟩
      by_cases hrw : r ∈ w
      · right
        have hp := List.perm_cons_erase hrw
        have hl := hp.length_eq
        have hs := hp.sum_eq
        refine ⟨w.erase r, by simp at hl; omega, fun a ha => hwR a (List.mem_of_mem_erase ha),
          (hmod _).mpr ?_⟩
        rw [List.sum_cons] at hs
        rwa [← hs]
      · exact Or.inl ⟨w, hw, fun a ha => (List.mem_cons.mp (hwR a ha)).resolve_left
          (fun h => hrw (h ▸ ha)), hsum⟩
    · rintro (⟨w, hw, hwE, hsum⟩ | ⟨w, hw, hwR, hsum⟩)
      · exact ⟨w, hw, fun a ha => List.mem_cons_of_mem _ (hwE a ha), hsum⟩
      · exact ⟨r :: w, by simp; omega, fun a ha => (List.mem_cons.mp ha).elim
          (fun h => h.symm ▸ List.mem_cons_self) (hwR a), by simpa using (hmod _).mp hsum⟩
  · have hzero (k' : ℕ) (L : List ℕ) : (reach d L k').testBit j = false :=
      Bool.eq_false_iff.mpr (fun h => hj (low_reach hd L k' j h))
    rw [hzero, hzero, decide_eq_false hj, Bool.false_and, Bool.false_or]

/-- The masks obtained by the shared sumset computation. -/
private def reachSums (d : ℕ) (E : List ℕ) : Sums :=
  ⟨reach d E 1, reach d E 2, reach d E 3, reach d E 4, reach d E 5⟩

private theorem adjoin_reachSums {r : ℕ} {E : List ℕ} (hr : r < d) (hE : ∀ a ∈ E, a < d) :
    adjoin d r (reachSums d E) = reachSums d (r :: E) := by
  unfold reachSums adjoin
  rw [reach_cons hr hE 4, reach_cons hr hE 3, reach_cons hr hE 2, reach_cons hr hE 1,
    reach_cons hr hE 0]
  rfl

/-- A passing subtree checks the support of each increasing extension within its fuel. -/
private theorem supportOK_of_visit {E Q : List ℕ} {next fuel : ℕ}
    (hE : ∀ a ∈ E, a < d) (hQ : ∀ a ∈ Q, next ≤ a ∧ a < d)
    (hsort : Q.Pairwise (· < ·)) (hfuel : Q.length ≤ fuel)
    (hmiss : (reach d (Q.reverse ++ E) 5).testBit b = false)
    (h : visit d b next E (reachSums d E) fuel = true) :
    supportOK d b (Q.reverse ++ E) (reach d (Q.reverse ++ E) 5) = true := by
  induction Q generalizing E next fuel with
  | nil =>
    simp only [List.reverse_nil, List.nil_append] at hmiss ⊢
    cases fuel with
    | zero => simpa only [visit, reachSums, hmiss, Bool.cond_false] using h
    | succ fuel =>
      rw [visit, show (reachSums d E).five = reach d E 5 from rfl, hmiss, Bool.cond_false,
        Bool.and_eq_true] at h
      exact h.1
  | cons r Q ih =>
    have hr := hQ r List.mem_cons_self
    have hsub (a : ℕ) (ha : a ∈ E) : a ∈ (r :: Q).reverse ++ E := List.mem_append_right _ ha
    have hEhit : (reach d E 5).testBit b = false := Bool.eq_false_iff.mpr fun hh => by
      have := testBit_reach_mono hsub 5 b hh
      rw [hmiss] at this
      contradiction
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      rw [visit, show (reachSums d E).five = reach d E 5 from rfl, hEhit, Bool.cond_false,
        Bool.and_eq_true, List.all_eq_true] at h
      have hmem : r ∈ List.range' next (d - next) := List.mem_range'_1.mpr ⟨hr.1, by omega⟩
      have hnext := h.2 r hmem
      rw [adjoin_reachSums hr.2 hE] at hnext
      rw [List.reverse_cons, List.append_assoc, List.singleton_append] at hmiss ⊢
      exact ih (by simpa using And.intro hr.2 hE)
        (fun a ha => ⟨by have := (List.pairwise_cons.mp hsort).1 a ha; omega,
          (hQ a (List.mem_cons_of_mem _ ha)).2⟩) (List.pairwise_cons.mp hsort).2
        (by simpa using hfuel) hmiss hnext

/-- Reversal preserves the reached residues. -/
private theorem reach_reverse (E : List ℕ) (hE : ∀ r ∈ E, r < d) (k : ℕ) :
    reach d E.reverse k = reach d E k := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Bool.eq_iff_iff, testBit_reach hd hE, testBit_reach hd (by simpa using hE)]
  simp

/-- A passing check covers the reversed label list of a support whose sums miss the target. -/
theorem supportOK_of_check {A : Finset (ZMod d)} (hd : 8 ≤ d) (hA : Support d 5 A)
    (hmiss : ¬ WordSum A 5 (b : ZMod d)) (h : check d b (List.range' 1 (d - 1)) = true) :
    supportOK d b (labelList A).reverse (reach d (labelList A) 5) = true := by
  have hrange (r : ℕ) (hr : r ∈ labelList A) := labelList_range hr
  have htarget : (reach d (labelList A).reverse 5).testBit b = false :=
    Bool.eq_false_iff.mpr fun hh => hmiss (wordSum_of_hit hA.zero_mem (by simp) hh)
  have hsort := labelList_pairwise A
  have hsize := hA.card
  have hlen := labelList_length hA.zero_mem
  have hrev : reach d (labelList A).reverse 5 = reach d (labelList A) 5 :=
    reach_reverse _ (fun r hr => (hrange r hr).2) _
  rw [← hrev]
  cases hE : labelList A with
  | nil =>
    have hd' : Nat.ble (8 * (([].reverse : List ℕ).length + 1)) d = true :=
      Nat.ble_eq.mpr (by simp; omega)
    simp only [supportOK, hd', Bool.true_or]
  | cons r Q =>
    have hr := hrange r (by simp [hE])
    have hmem : r ∈ List.range' 1 (d - 1) := List.mem_range'_1.mpr ⟨by omega, by omega⟩
    have hroot := List.all_eq_true.mp h r hmem
    have hempty : emptySums = reachSums d [] := rfl
    rw [hempty, adjoin_reachSums hr.2 (by simp)] at hroot
    rw [hE, List.reverse_cons] at htarget
    rw [List.reverse_cons]
    rw [hE, List.length_cons] at hlen
    rw [hE, List.pairwise_cons] at hsort
    exact supportOK_of_visit (by simpa using hr.2)
      (fun a ha => ⟨by have := hsort.1 a ha; omega, (hrange a (by simp [hE, ha])).2⟩) hsort.2
      (by omega) htarget hroot

end Erdos361.Certificates.LowBandsDense.Band5Top
