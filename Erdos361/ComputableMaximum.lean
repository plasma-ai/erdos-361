module

public import Erdos361.ComputableRationals
public import Erdos361.Statement
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.Sublists

/-!
# Finite computation of the maximum avoiding size

Sublists enumerate subsets of a list with no repeated elements. Applying
this twice gives a primitive recursive search for the maximum size.
-/

@[expose] public section

namespace Erdos361

private theorem primrec_sublists : Primrec (@List.sublists' ℕ) := by
  have h : Primrec₂ (fun (_ : List ℕ) (p : ℕ × List (List ℕ)) =>
      p.2 ++ p.2.map (List.cons p.1)) := by
    have hs : Primrec (fun p : List ℕ × ℕ × List (List ℕ) => p.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hm : Primrec (fun p : List ℕ × ℕ × List (List ℕ) => p.2.2.map (List.cons p.2.1)) :=
      Primrec.list_map hs
        (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂
    exact (Primrec.list_append.comp hs hm).to₂
  apply (Primrec.list_foldr Primrec.id (Primrec.const ([[]] : List (List ℕ))) h).of_eq
  intro l
  change l.foldr (fun a ls => ls ++ ls.map (List.cons a)) [[]] = l.sublists'
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, List.sublists'_cons]

private theorem primrec_list_sum : Primrec (List.sum : List ℕ → ℕ) := by
  have h : Primrec₂ (fun (_ : List ℕ) (p : ℕ × ℕ) => p.1 + p.2) :=
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  apply (Primrec.list_foldr Primrec.id (Primrec.const 0) h).of_eq
  intro l
  change l.foldr (· + ·) 0 = l.sum
  induction l <;> simp [*]

/-- Test whether every sublist has sum different from the target. -/
def avoidsList (A : List ℕ) (n : ℕ) : Bool :=
  A.sublists'.all fun B => decide (B.sum ≠ n)

private theorem primrec_avoidsList : Primrec₂ avoidsList := by
  have h : PrimrecRel (fun (B : List ℕ) (n : ℕ) => B.sum ≠ n) :=
    (Primrec.eq.comp (primrec_list_sum.comp Primrec.fst) Primrec.snd).not
  have hp : PrimrecPred (fun p : List ℕ × ℕ => avoidsList p.1 p.2 = true) :=
    (h.forall_mem_list.comp (primrec_sublists.comp Primrec.fst) Primrec.snd).of_eq
      (fun p => by simp [avoidsList])
  have hdec : Primrec (fun p : List ℕ × ℕ => avoidsList p.1 p.2) :=
    hp.decide.of_eq fun p => by simp
  exact hdec.to₂

private theorem sublist_toFinset {A B : List ℕ} (h : A.Sublist B) :
    A.toFinset ⊆ B.toFinset := by
  intro x hx
  exact List.mem_toFinset.mpr (h.subset (List.mem_toFinset.mp hx))

private theorem exists_sublist_toFinset {A : Finset ℕ} {B : List ℕ} (h : A ⊆ B.toFinset) :
    ∃ C : List ℕ, C.Sublist B ∧ C.toFinset = A := by
  refine ⟨B.filter (fun a => decide (a ∈ A)), List.filter_sublist, ?_⟩
  ext a
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun ha => ⟨List.mem_toFinset.mp (h ha), ha⟩⟩

private theorem sum_toFinset_eq {B : List ℕ} (hB : B.Nodup) :
    ∑ b ∈ B.toFinset, b = B.sum := by
  induction B with
  | nil => simp
  | cons b B ih =>
    obtain ⟨hb, hB⟩ := List.nodup_cons.mp hB
    simp [Finset.sum_insert, List.mem_toFinset, hb, ih hB]

private theorem avoidsList_iff {A : List ℕ} (hA : A.Nodup) (n : ℕ) :
    avoidsList A n = true ↔ Avoids A.toFinset n := by
  simp only [avoidsList, List.all_eq_true, decide_eq_true_eq, List.mem_sublists', Avoids,
    Finset.mem_powerset]
  constructor
  · intro h B hB
    obtain ⟨C, hC, rfl⟩ := exists_sublist_toFinset hB
    rw [sum_toFinset_eq (hC.nodup hA)]
    exact h C hC
  · intro h B hB
    rw [← sum_toFinset_eq (hB.nodup hA)]
    exact h _ (sublist_toFinset hB)

/-- Enumerate the interval of positive integers through the given endpoint. -/
def intervalList (m : ℕ) : List ℕ :=
  (List.range m).map Nat.succ

private theorem intervalList_toFinset (m : ℕ) : (intervalList m).toFinset = Finset.Icc 1 m := by
  ext a
  simp only [intervalList, List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨b, hb, rfl⟩
    omega
  · rintro ⟨ha, hm⟩
    exact ⟨a - 1, by omega, by omega⟩

private theorem intervalList_nodup (m : ℕ) : (intervalList m).Nodup :=
  (List.nodup_range).map Nat.succ_injective

/-- Exhaustive search over all subsets of the interval with the coded endpoint. -/
def computedMaximum (c : NonnegRatCode) (n : ℕ) : ℕ :=
  let m := c.1 * n / (c.2 + 1)
  (intervalList m).sublists'.foldr
    (fun A best => max (if avoidsList A n then A.length else 0) best) 0

/-- The finite search is primitive recursive in the rational code and modulus. -/
theorem primrec_computedMaximum : Primrec₂ computedMaximum := by
  have hm : Primrec (fun p : NonnegRatCode × ℕ => p.1.1 * p.2 / (p.1.2 + 1)) :=
    Primrec.nat_div.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
  have hi : Primrec intervalList :=
    Primrec.list_map Primrec.list_range (Primrec.succ.comp Primrec.snd).to₂
  have hstep : Primrec₂ (fun (p : NonnegRatCode × ℕ) (s : List ℕ × ℕ) =>
      max (if avoidsList s.1 p.2 then s.1.length else 0) s.2) := by
    have h : Primrec (fun p : (NonnegRatCode × ℕ) × List ℕ × ℕ =>
        bif avoidsList p.2.1 p.1.2 then p.2.1.length else 0) :=
      Primrec.cond
        (primrec_avoidsList.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 0)
    have h' : Primrec (fun p : (NonnegRatCode × ℕ) × List ℕ × ℕ =>
        if avoidsList p.2.1 p.1.2 then p.2.1.length else 0) :=
      h.of_eq fun p => by cases avoidsList p.2.1 p.1.2 <;> rfl
    exact (Primrec.nat_max.comp h' (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.list_foldr (primrec_sublists.comp (hi.comp hm)) (Primrec.const 0) hstep).to₂

private theorem foldr_max_le_iff (l : List (List ℕ)) (f : List ℕ → ℕ) (b : ℕ) :
    l.foldr (fun A m => max (f A) m) 0 ≤ b ↔ ∀ A ∈ l, f A ≤ b := by
  induction l <;> simp [*]

/-- The search returns the extremum in the statement of the problem. -/
theorem computedMaximum_eq (c : NonnegRatCode) (n : ℕ) :
    computedMaximum c n = maximumSize c.decode n := by
  classical
  let m := c.1 * n / (c.2 + 1)
  have hm : ⌊c.decode * n⌋₊ = m := by
    unfold NonnegRatCode.decode m
    rw [div_mul_eq_mul_div, ← Nat.cast_mul, ← Nat.cast_one, ← Nat.cast_add,
      Nat.floor_div_eq_div]
  unfold computedMaximum maximumSize
  rw [hm]
  apply le_antisymm
  · apply (foldr_max_le_iff _ _ _).mpr
    intro A hA
    by_cases h : avoidsList A n
    · have hsub := List.mem_sublists'.mp hA
      have hnd := hsub.nodup (intervalList_nodup m)
      have hmem : A.toFinset ∈ ((Finset.Icc 1 m).powerset).filter (fun B => Avoids B n) := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr ?_, (avoidsList_iff hnd n).mp h⟩
        simpa only [intervalList_toFinset] using sublist_toFinset hsub
      simpa only [ite_eq_left h, List.toFinset_card_of_nodup hnd] using
        (Finset.le_sup (f := Finset.card) hmem)
    · simp [h]
  · apply Finset.sup_le
    intro A hA
    obtain ⟨hsub, hav⟩ := Finset.mem_filter.mp hA
    rw [Finset.mem_powerset, ← intervalList_toFinset] at hsub
    obtain ⟨B, hB, rfl⟩ := exists_sublist_toFinset hsub
    have hnd := hB.nodup (intervalList_nodup m)
    have h := (foldr_max_le_iff (intervalList m).sublists'
      (fun A => if avoidsList A n then A.length else 0) _).mp le_rfl B
      (List.mem_sublists'.mpr hB)
    simpa only [List.toFinset_card_of_nodup hnd, ite_eq_left ((avoidsList_iff hnd n).mpr hav)] using h

end Erdos361
