module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Basic

/-! # Level checks for literal exclusions of half-word pairs

A literal exclusion shows that every pair `0 ∈ U ⊆ V` in `ZMod e` of a given rank has
`t ∈ X + X` for the half-word sum `X = (U + U) + (V + V)`, so the target `t` is not missed.
The sets `V` with `t ∉ (V + V) + (V + V)` are listed by size: each level comes from the one
below by inserting a label, and missing the target is inherited by subsets, so the check that
every insertion into a listed set either hits the target or is listed again covers every such
set. At the final levels, each choice of the nonzero labels of `U` is checked to hit the
target. Labels are natural numbers below `e`, and sets are increasing lists. -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.T4Exclusion

/-- Membership of a label in a list. -/
def memLabel (a : ℕ) (l : List ℕ) : Bool := l.any (Nat.beq a)

/-- The labels of a list without repeats. -/
def nub : List ℕ → List ℕ
  | [] => []
  | a :: l => cond (memLabel a (nub l)) (nub l) (a :: nub l)

/-- The cyclic sumset of two label lists. -/
def sums (e : ℕ) (A B : List ℕ) : List ℕ :=
  nub (A.flatMap fun a => B.map fun b => Nat.mod (Nat.add a b) e)

/-- The sumset of a label list with itself contains `t`. -/
def hits (e t : ℕ) (X : List ℕ) : Bool :=
  X.any fun x => X.any fun y => Nat.beq (Nat.mod (Nat.add x y) e) t

/-- The fourfold sumset of `V` contains the target. -/
def quadHits (e t : ℕ) (V : List ℕ) : Bool := hits e t (sums e V V)

/-- The half-word sum of `U` and `V` doubled contains the target. -/
def pairHits (e t : ℕ) (U V : List ℕ) : Bool := hits e t (sums e (sums e U U) (sums e V V))

/-- Insert a label into an increasing list. -/
def insertLabel (c : ℕ) : List ℕ → List ℕ
  | [] => [c]
  | a :: l => cond (Nat.ble c a) (c :: a :: l) (a :: insertLabel c l)

/-- Equality of label lists. -/
def sameLabels : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: l, b :: m => Nat.beq a b && sameLabels l m
  | _, _ => false

/-- Every insertion of a label below `e` into a set of `L` is already there, hits the target,
or is a set of `L'`. -/
def stepOK (e t : ℕ) (L L' : List (List ℕ)) : Bool :=
  L.all fun l => (List.range e).all fun c =>
    memLabel c l || quadHits e t (c :: l) || L'.any (sameLabels (insertLabel c l))

/-- Every choice of `r` further labels of `V` added to `U` hits the target. -/
def extendOK (e t : ℕ) (V : List ℕ) : List ℕ → ℕ → Bool
  | U, 0 => pairHits e t U V
  | U, r + 1 => V.all fun c => memLabel c U || extendOK e t V (c :: U) r

variable {e : ℕ}

/-- The residues of a label list. -/
def labelSet (e : ℕ) (l : List ℕ) : Finset (ZMod e) := (l.map fun a : ℕ => (a : ZMod e)).toFinset

theorem mem_labelSet {l : List ℕ} {x : ZMod e} : x ∈ labelSet e l ↔ ∃ a ∈ l, (a : ZMod e) = x := by
  simp [labelSet]

theorem memLabel_iff {a : ℕ} {l : List ℕ} : memLabel a l = true ↔ a ∈ l := by
  unfold memLabel
  rw [List.any_eq_true]
  constructor
  · rintro ⟨b, hb, h⟩
    rw [Nat.eq_of_beq_eq_true h]
    exact hb
  · exact fun h => ⟨a, h, Nat.beq_refl a⟩

private theorem cast_mod_add (x y : ℕ) : ((Nat.mod (Nat.add x y) e : ℕ) : ZMod e) = x + y := by
  change (((x + y) % e : ℕ) : ZMod e) = _
  rw [ZMod.natCast_mod, Nat.cast_add]

theorem mem_nub {a : ℕ} : ∀ {l : List ℕ}, a ∈ nub l ↔ a ∈ l
  | [] => by simp [nub]
  | b :: l => by
    unfold nub
    cases h : memLabel b (nub l)
    · simp [mem_nub (l := l)]
    · rw [memLabel_iff, mem_nub] at h
      simp only [Bool.cond_true, mem_nub (l := l), List.mem_cons]
      exact ⟨Or.inr, fun h' => h'.elim (fun h'' => h'' ▸ h) id⟩

theorem labelSet_sums (A B : List ℕ) : labelSet e (sums e A B) = labelSet e A + labelSet e B := by
  ext x
  simp only [mem_labelSet, sums, mem_nub, List.mem_flatMap, List.mem_map, Finset.mem_add]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨a, ⟨a, ha, rfl⟩, b, ⟨b, hb, rfl⟩, (cast_mod_add a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, b, hb, rfl⟩, cast_mod_add a b⟩

theorem hits_sound {t : ℕ} {X : List ℕ} (h : hits e t X = true) :
    (t : ZMod e) ∈ labelSet e X + labelSet e X := by
  simp only [hits, List.any_eq_true, Nat.beq_eq] at h
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  refine Finset.mem_add.mpr ⟨x, mem_labelSet.mpr ⟨x, hx, rfl⟩, y, mem_labelSet.mpr ⟨y, hy, rfl⟩,
    ?_⟩
  rw [← hxy, cast_mod_add]

theorem quadHits_sound {t : ℕ} {V : List ℕ} (h : quadHits e t V = true) :
    (t : ZMod e) ∈ (labelSet e V + labelSet e V) + (labelSet e V + labelSet e V) := by
  simpa [quadHits, labelSet_sums] using hits_sound h

theorem pairHits_sound {t : ℕ} {U V : List ℕ} (h : pairHits e t U V = true) :
    (t : ZMod e) ∈ ((labelSet e U + labelSet e U) + (labelSet e V + labelSet e V)) +
      ((labelSet e U + labelSet e U) + (labelSet e V + labelSet e V)) := by
  simpa [pairHits, labelSet_sums] using hits_sound h

theorem mem_insertLabel {c x : ℕ} : ∀ {l : List ℕ}, x ∈ insertLabel c l ↔ x = c ∨ x ∈ l
  | [] => by simp [insertLabel]
  | a :: l => by
    unfold insertLabel
    cases Nat.ble c a
    · simp only [Bool.cond_false, List.mem_cons, mem_insertLabel (l := l)]
      tauto
    · simp

theorem eq_of_sameLabels : ∀ {l m : List ℕ}, sameLabels l m = true → l = m
  | [], [], _ => rfl
  | a :: l, b :: m, h => by
    simp only [sameLabels, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, eq_of_sameLabels h.2]

/-- The sets of size `k` containing zero and missing the target in their fourfold sumset are
the residues of lists in `L`. -/
def Covered (e t k : ℕ) (L : List (List ℕ)) : Prop :=
  ∀ V : Finset (ZMod e), 0 ∈ V → V.card = k → (t : ZMod e) ∉ (V + V) + (V + V) →
    ∃ l ∈ L, labelSet e l = V

theorem covered_one (t : ℕ) : Covered e t 1 [[0]] := by
  intro V h0 hV _
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hV
  refine ⟨[0], List.mem_singleton_self _, ?_⟩
  rw [Finset.mem_singleton] at h0
  simp [labelSet, h0]

theorem covered_succ [NeZero e] {t k : ℕ} {L L' : List (List ℕ)} (hL : Covered e t k L) (hk : 1 ≤ k)
    (hstep : stepOK e t L L' = true) : Covered e t (k + 1) L' := by
  intro V h0 hV hmiss
  obtain ⟨c, hc, hc0⟩ := Finset.exists_mem_ne (by omega : 1 < V.card) 0
  have hW0 : 0 ∈ V.erase c := Finset.mem_erase.mpr ⟨Ne.symm hc0, h0⟩
  have hWc : (V.erase c).card = k := by rw [Finset.card_erase_of_mem hc, hV, Nat.add_sub_cancel]
  have hsub := Finset.erase_subset c V
  have hWmiss : (t : ZMod e) ∉ (V.erase c + V.erase c) + (V.erase c + V.erase c) :=
    fun h => hmiss (Finset.add_subset_add (Finset.add_subset_add hsub hsub)
      (Finset.add_subset_add hsub hsub) h)
  obtain ⟨l, hl, hlW⟩ := hL _ hW0 hWc hWmiss
  have hcl : labelSet e (c.val :: l) = V := by
    rw [← Finset.insert_erase hc, ← hlW]
    simp [labelSet]
  simp only [stepOK, List.all_eq_true, List.mem_range, Bool.or_eq_true] at hstep
  rcases hstep l hl c.val (ZMod.val_lt c) with (hmem | hquad) | hnew
  · rw [memLabel_iff] at hmem
    have : c ∈ V.erase c := hlW ▸ mem_labelSet.mpr ⟨c.val, hmem, ZMod.natCast_zmod_val c⟩
    simp at this
  · exact absurd (hcl ▸ quadHits_sound hquad) hmiss
  · obtain ⟨l', hl', hsame⟩ := List.any_eq_true.mp hnew
    refine ⟨l', hl', ?_⟩
    rw [← eq_of_sameLabels hsame, ← hcl]
    ext x
    simp [mem_labelSet, mem_insertLabel]

theorem extendOK_sound {t : ℕ} {V : List ℕ} :
    ∀ {r : ℕ} {u : List ℕ} {U : Finset (ZMod e)}, extendOK e t V u r = true →
      labelSet e u ⊆ U → U ⊆ labelSet e V → r ≤ (U \ labelSet e u).card →
      (t : ZMod e) ∈ ((U + U) + (labelSet e V + labelSet e V)) +
        ((U + U) + (labelSet e V + labelSet e V))
  | 0, u, U, h, hu, _, _ => by
    have h' := pairHits_sound h
    exact Finset.add_subset_add
      (Finset.add_subset_add (Finset.add_subset_add hu hu) le_rfl)
      (Finset.add_subset_add (Finset.add_subset_add hu hu) le_rfl) h'
  | r + 1, u, U, h, hu, hUV, hr => by
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (U \ labelSet e u).card)
    rw [Finset.mem_sdiff] at hc
    obtain ⟨a, ha, rfl⟩ := mem_labelSet.mp (hUV hc.1)
    simp only [extendOK, List.all_eq_true, Bool.or_eq_true] at h
    rcases h a ha with hmem | hnext
    · exact absurd (mem_labelSet.mpr ⟨a, memLabel_iff.mp hmem, rfl⟩) hc.2
    · have hins : labelSet e (a :: u) = insert (a : ZMod e) (labelSet e u) := by
        simp [labelSet]
      refine extendOK_sound hnext (hins ▸ Finset.insert_subset hc.1 hu) hUV ?_
      rw [hins, Finset.sdiff_insert, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hc)]
      omega

/-- **Literal exclusion.** If the level `L` covers the sets `V` of size `s` and every choice
of `r` nonzero labels of `U` hits the target, every pair of these sizes hits the target. -/
theorem hits_of_levels {t s r : ℕ} {L : List (List ℕ)} (hL : Covered e t s L)
    (hfin : L.all (fun l => extendOK e t l [0] r) = true) {U V : Finset (ZMod e)} (h0 : 0 ∈ U)
    (hUV : U ⊆ V) (hV : V.card = s) (hU : U.card = r + 1) :
    (t : ZMod e) ∈ ((U + U) + (V + V)) + ((U + U) + (V + V)) := by
  by_contra hmiss
  have hVX : V + V ⊆ (U + U) + (V + V) := fun x hx =>
    Finset.mem_add.mpr ⟨0, Finset.mem_add.mpr ⟨0, h0, 0, h0, zero_add 0⟩, x, hx, zero_add x⟩
  obtain ⟨l, hl, rfl⟩ := hL V (hUV h0) hV fun h => hmiss (Finset.add_subset_add hVX hVX h)
  have h0' : labelSet e [0] = {0} := by simp [labelSet]
  refine hmiss (extendOK_sound (List.all_eq_true.mp hfin l hl) (h0' ▸ by simpa using h0) hUV ?_)
  rw [h0', Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem h0, hU, Nat.add_sub_cancel]

end Erdos361.Certificates.T4Exclusion
