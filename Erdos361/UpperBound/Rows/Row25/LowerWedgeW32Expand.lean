module

public import Erdos361.UpperBound.Rows.Row25.LowerWedgeW32Scalar
import Erdos361.Certificates.Row3Grid.Sound
import Erdos361.UpperBound.Rows.Row25.HighWords
import Lean.Elab.Tactic.Omega

/-! # Expand a W32 word without losing the original slot indexing -/

@[expose] public section

open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row25

namespace LowerWedgeW32Recipe

/-- Expand a compressed word with a chosen copy count at each coordinate. -/
def expandedBy (W : LowerWedgeW32Recipe) (copies : ℕ → ℕ) : List ℕ :=
  (List.range W.slots.length).flatMap fun i => List.replicate (copies i) i

/-- Repeat each compressed coordinate its prescribed number of times. -/
def expanded (W : LowerWedgeW32Recipe) : List ℕ := W.expandedBy W.copies

private theorem sum_expanded_aux {α : Type*} [AddCommMonoid α] (I : List ℕ)
    (copies : ℕ → ℕ) (f : ℕ → α) :
    ((I.flatMap fun i => List.replicate (copies i) i).map f).sum =
      (I.map fun i => copies i • f i).sum := by
  induction I with
  | nil => simp
  | cons i I ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
        List.sum_replicate, ih, List.map_cons, List.sum_cons]

/-- A sum over an expanded word equals the scalar with its chosen weights. -/
theorem sum_expandedBy {α : Type*} [AddCommMonoid α] (W : LowerWedgeW32Recipe)
    (copies : ℕ → ℕ) (f : ℕ → α) :
    (∑ i : Fin (W.expandedBy copies).length, f ((W.expandedBy copies).get i)) =
      ((List.range W.slots.length).map fun i => copies i • f i).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn (f ∘ (W.expandedBy copies).get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]
  exact sum_expanded_aux _ _ _

/-- Use the multiplicities in the sparse word. -/
theorem sum_expanded {α : Type*} [AddCommMonoid α] (W : LowerWedgeW32Recipe) (f : ℕ → α) :
    (∑ i : Fin W.expanded.length, f (W.expanded.get i)) =
      ((List.range W.slots.length).map fun i => W.copies i • f i).sum :=
  W.sum_expandedBy W.copies f

/-- Group an expanded sumset into its original set multiplicities. -/
theorem sumFinset_expanded {G : Type} [AddCommMonoid G] [DecidableEq G]
    (W : LowerWedgeW32Recipe) (A : ℕ → Finset G) :
    sumFinset (fun i : Fin W.expanded.length => A (W.expanded.get i)) =
      ∑ i ∈ Finset.range W.slots.length, W.copies i • A i := by
  rw [high_sumFinset_eq_sum, sum_expanded]
  have hsum (n : ℕ) (f : ℕ → Finset G) :
      ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
  exact hsum _ _

/-- Split out four unchanged top copies. The remaining word contains zero. -/
theorem expanded_fourTop {e : ℕ} (W : LowerWedgeW32Recipe) (A : ℕ → Finset (ZMod e))
    (hzero : ∀ i, (0 : ZMod e) ∈ A i) (hp : 0 < W.slots.length) (h4 : 4 ≤ W.copies 0) :
    ∃ R : Finset (ZMod e), (0 : ZMod e) ∈ R ∧
      sumFinset (fun i : Fin W.expanded.length => A (W.expanded.get i)) =
        ((A 0 + A 0) + (A 0 + A 0)) + R := by
  classical
  let J := (Finset.range W.slots.length).erase 0
  let G := ∑ i ∈ J, W.copies i • A i
  have hz (d : ℕ) (i : ℕ) : (0 : ZMod e) ∈ d • A i := by
    simpa only [nsmul_zero] using Finset.nsmul_mem_nsmul (n := d) (hzero i)
  have hG : (0 : ZMod e) ∈ G := by
    unfold G
    induction J using Finset.induction_on with
    | empty => simp
    | @insert i J hi ih =>
        rw [Finset.sum_insert hi]
        simpa only [zero_add] using Finset.add_mem_add (hz (W.copies i) i) ih
  refine ⟨(W.copies 0 - 4) • A 0 + G, ?_, ?_⟩
  · simpa only [zero_add] using Finset.add_mem_add (hz (W.copies 0 - 4) 0) hG
  have hsum := Finset.sum_erase_add (Finset.range W.slots.length)
    (fun i => W.copies i • A i) (Finset.mem_range.mpr hp)
  have hsplit : W.copies 0 • A 0 = (4 : ℕ) • A 0 + (W.copies 0 - 4) • A 0 := by
    rw [← add_nsmul, Nat.add_sub_of_le h4]
  have hfour : (4 : ℕ) • A 0 = (A 0 + A 0) + (A 0 + A 0) := by
    rw [show (4 : ℕ) = 2 + 2 by decide, add_nsmul, two_nsmul]
  rw [W.sumFinset_expanded, ← hsum, hsplit, hfour]
  change G + (((A 0 + A 0) + (A 0 + A 0)) + (W.copies 0 - 4) • A 0) = _
  ac_rfl

/-- An even expanded word is the sum of two identical half words. -/
theorem sum_expanded_half {α : Type*} [AddCommMonoid α] (W : LowerWedgeW32Recipe)
    (he : ∀ i < W.slots.length, W.copies i % 2 = 0) (f : ℕ → α) :
    (∑ i : Fin W.expanded.length, f (W.expanded.get i)) =
      (∑ i : Fin (W.expandedBy (fun j => W.copies j / 2)).length,
        f ((W.expandedBy (fun j => W.copies j / 2)).get i)) +
      ∑ i : Fin (W.expandedBy (fun j => W.copies j / 2)).length,
        f ((W.expandedBy (fun j => W.copies j / 2)).get i) := by
  rw [sum_expanded, sum_expandedBy, ← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [← add_nsmul]
  congr 1
  have h := he i (List.mem_range.mp hi)
  omega

/-- In an even word the actual quotient has only the half-word credit. -/
theorem expanded_halfCredit {e n : ℕ} [NeZero e] (W : LowerWedgeW32Recipe)
    (A : ℕ → Finset (ZMod e)) (hA : ∀ i, (A i).Nonempty)
    (he : ∀ i < W.slots.length, W.copies i % 2 = 0) (hn : Even n)
    (hh : 1 ≤ (W.expandedBy (fun j => W.copies j / 2)).length)
    (haper : Aperiodic (sumFinset (fun i : Fin W.expanded.length => A (W.expanded.get i))))
    (hmiss : (n : ZMod e) ∉ sumFinset (fun i : Fin W.expanded.length => A (W.expanded.get i))) :
    (∑ i : Fin W.expanded.length, (A (W.expanded.get i)).card) + 2 + (2 - e % 2) ≤
      e + W.expanded.length := by
  let H := W.expandedBy (fun j => W.copies j / 2)
  let B (i : Fin H.length) := A (H.get i)
  have hdouble : sumFinset (fun i : Fin W.expanded.length => A (W.expanded.get i)) =
      sumFinset B + sumFinset B := by
    simp only [high_sumFinset_eq_sum, B, H]
    exact W.sum_expanded_half he A
  have hcredit := lowerWedge_halfCredit B hh (fun i => hA _) hn
    (by rwa [← hdouble]) (by rwa [← hdouble])
  have hlen := W.sum_expanded_half he (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlen
  have hweight := W.sum_expanded_half he (fun i => (A i).card)
  change (∑ i : Fin W.expanded.length, (A (W.expanded.get i)).card) =
    (∑ i : Fin H.length, (B i).card) + ∑ i : Fin H.length, (B i).card at hweight
  change W.expanded.length = H.length + H.length at hlen
  omega

/-- Subtract the zero label from each copy after counting the whole word. -/
theorem compressed_credit {e : ℕ} (W : LowerWedgeW32Recipe) (A : ℕ → Finset (ZMod e))
    (hzero : ∀ i < W.slots.length, (0 : ZMod e) ∈ A i)
    (hcredit : (∑ i : Fin W.expanded.length, (A (W.expanded.get i)).card) +
      2 + W.fixedCharge e ≤ e + W.expanded.length) :
    ((List.range W.slots.length).map fun i => W.copies i * ((A i).card - 1)).sum ≤
      e - 2 - W.fixedCharge e := by
  have hlen := W.sum_expanded (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlen
  have hcount := W.sum_expanded (fun i => (A i).card)
  simp only [smul_eq_mul] at hcount
  rw [hcount] at hcredit
  have hdecomp :
      ((List.range W.slots.length).map fun i => W.copies i * (A i).card).sum =
        ((List.range W.slots.length).map fun i => W.copies i * ((A i).card - 1)).sum +
        ((List.range W.slots.length).map W.copies).sum := by
    rw [← List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    have hc : 1 ≤ (A i).card := Finset.card_pos.mpr ⟨0, hzero i (List.mem_range.mp hi)⟩
    rw [← Nat.mul_succ, show ((A i).card - 1).succ = (A i).card by omega]
  rw [hdecomp, ← hlen] at hcredit
  omega

/-- The compressed rank vector of a projected support family. -/
def rankVector {e : ℕ} (W : LowerWedgeW32Recipe) (A : ℕ → Finset (ZMod e)) : List ℕ :=
  List.ofFn fun i : Fin W.slots.length => (A i).card - 1

/-- The actual nested supports and their full-word credit give the admissible
vector required by the bounded-order checker. -/
theorem rankVector_admissible {e : ℕ} [NeZero e] (W : LowerWedgeW32Recipe)
    (A : ℕ → Finset (ZMod e)) (hzero : ∀ i < W.slots.length, (0 : ZMod e) ∈ A i)
    (hpos : ∀ i < W.slots.length, 0 < W.copies i)
    (hnest : ∀ i < W.slots.length, ∀ j < W.slots.length, i < j → A j ⊆ A i)
    (hcredit : (∑ i : Fin W.expanded.length, (A (W.expanded.get i)).card) +
      2 + W.fixedCharge e ≤ e + W.expanded.length) :
    LowerWedgeRankVector (W.slots.map Prod.snd) (e - 2 - W.fixedCharge e) e (W.rankVector A) := by
  have hlen : (W.slots.map Prod.snd).length = (W.rankVector A).length := by simp [rankVector]
  have hpair : (W.rankVector A).Pairwise (fun i j => j ≤ i) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    exact Nat.sub_le_sub_right (Finset.card_le_card (hnest i i.isLt j j.isLt hij)) 1
  have hz :
      List.zipWith (· * ·) (W.slots.map Prod.snd) (W.rankVector A) =
        (List.range W.slots.length).map (fun i => W.copies i * ((A i).card - 1)) := by
    apply List.ext_getElem
    · simp [rankVector]
    · intro i hi hj
      have hi' : i < W.slots.length := by simpa using hj
      simp [rankVector, copies, List.getElem?_eq_getElem hi']
  have hcost := W.compressed_credit A hzero hcredit
  rw [← hz] at hcost
  refine lowerWedgeRankVector_of_credit hlen ?_ hcost hpair ?_
  · intro k hk
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hk
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hv
    have hc := hpos i i.isLt
    have hv' : W.slots[i.val] = v := hi
    simpa only [copies, List.getElem?_eq_getElem i.isLt, Option.getD_some, hv'] using hc
  · intro k hk
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
    have hc := Finset.card_le_univ (A i)
    rw [ZMod.card] at hc
    exact (Nat.sub_le _ _).trans hc

/-- Group a real sum over words into the weighted window objective. -/
theorem sum_expanded_real (W : LowerWedgeW32Recipe) (f : ℕ → ℝ) :
    (∑ i : Fin W.expanded.length, f (W.expanded.get i)) =
      ∑ i ∈ Finset.range W.slots.length, (W.copies i : ℝ) * f i := by
  simpa only [nsmul_eq_mul, Certificates.Row3Grid.sum_range_list] using W.sum_expanded f

/-- Every compressed coordinate of positive multiplicity has a representative
among the expanded slots. -/
theorem exists_expanded_get (W : LowerWedgeW32Recipe) {i : ℕ}
    (hi : i < W.slots.length) (hcopies : 0 < W.copies i) :
    ∃ j : Fin W.expanded.length, W.expanded.get j = i := by
  have hm : i ∈ W.expanded := by
    unfold expanded expandedBy
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_replicate.mpr ⟨hcopies.ne', rfl⟩⟩
  exact List.mem_iff_get.mp hm

/-- The expanded length is the arity stored in the recipe. -/
theorem length_expanded (W : LowerWedgeW32Recipe) : W.expanded.length = W.arity := by
  have h := W.sum_expanded (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  rw [h]
  unfold arity
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i < W.slots.length := by simpa using hj
    simp [copies, List.getElem?_eq_getElem hi']

/-- The compressed coordinate of every expanded slot is in range. -/
theorem expanded_get_lt (W : LowerWedgeW32Recipe) (j : Fin W.expanded.length) :
    W.expanded.get j < W.slots.length := by
  have hmem := List.get_mem W.expanded j
  unfold expanded expandedBy at hmem
  obtain ⟨i, hi, hj⟩ := List.mem_flatMap.mp hmem
  have heq := List.eq_of_mem_replicate hj
  exact heq.symm ▸ List.mem_range.mp hi

/-- Read the compressed coordinate of an expanded slot. -/
def compressedIndex (W : LowerWedgeW32Recipe) (j : Fin W.expanded.length) :
    Fin W.slots.length := ⟨W.expanded.get j, W.expanded_get_lt j⟩

/-- Choose the expanded slot representing each positive-multiplicity coordinate. -/
noncomputable def representative (W : LowerWedgeW32Recipe)
    (hpos : ∀ i < W.slots.length, 0 < W.copies i) (i : Fin W.slots.length) :
    Fin W.expanded.length :=
  (W.exists_expanded_get i.isLt (hpos i i.isLt)).choose

@[simp] theorem compressed_representative (W : LowerWedgeW32Recipe)
    (hpos : ∀ i < W.slots.length, 0 < W.copies i) (i : Fin W.slots.length) :
    W.compressedIndex (W.representative hpos i) = i := by
  apply Fin.ext
  exact (W.exists_expanded_get i.isLt (hpos i i.isLt)).choose_spec

end LowerWedgeW32Recipe
end Erdos361.Row25
