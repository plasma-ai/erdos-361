module

public import Erdos361.Certificates.Row0Missing13.CensusBounds
public import Erdos361.Certificates.Row0Missing13.CensusMatching
import Mathlib.Tactic.Linarith

/-! # Coverage of the increasing-label search -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.Row0Missing13.CensusKernel

variable {e b : ℕ} [NeZero e]

/-- A node covers a support if its prefix lies inside the support and its remaining pool can
supply the rest. Its masks describe the powers of the prefix. -/
structure Contains (node : Node) (A : Finset (ZMod e)) : Prop where
  /-- The current sumset masks are correct. -/
  sums : Represents node.sums (decode e node.sums.one)
  /-- Every prefix label is in the support. -/
  lower : decode e node.sums.one ⊆ A
  /-- All other labels of the support are available for extension. -/
  upper : A ⊆ decode e node.sums.one ∪ decode e node.remaining

omit [NeZero e] in
/-- A child is a pool label with the extended sumsets. -/
private theorem mem_children {node : Node} {p : ℕ × Sums} (h : p ∈ children e b node) :
    ∃ x ∈ labels e node.remaining, p = (x, extend e node.sums x) := by
  unfold children at h
  split at h
  · simp at h
  · obtain ⟨x, hx, hp⟩ := List.mem_filterMap.mp h
    refine ⟨x, hx, ?_⟩
    cases hc : (Nat.ble (rank e (extend e node.sums x).two) (doubleCap e) &&
        !(extend e node.sums x).four.testBit b) with
    | false => simp [hc] at hp
    | true => simpa [hc] using hp.symm

omit [NeZero e] in
/-- A child's label is below the order. -/
private theorem child_fst_lt {node : Node} {p : ℕ × Sums} (h : p ∈ children e b node) :
    p.1 < e := by
  obtain ⟨x, hx, rfl⟩ := mem_children h
  exact lt_of_mem_labels hx

/-- A child's sumsets are those of the prefix with its label inserted. -/
private theorem child_state {node : Node} {P : Finset (ZMod e)} {p : ℕ × Sums}
    (hP : Represents node.sums P) (h : p ∈ children e b node) :
    Represents p.2 (insert (p.1 : ZMod e) P) := by
  obtain ⟨x, hx, rfl⟩ := mem_children h
  exact hP.extend (lt_of_mem_labels hx)

/-- A support label outside the prefix opens a child. -/
private theorem child_mem_of_support {node : Node} {A : Finset (ZMod e)} {x : ℕ}
    (hb : b < e) (hnode : Contains node A) (hRank : A.card ≤ rankCap e)
    (hd : (A + A).card ≤ doubleCap e)
    (hmiss : (b : ZMod e) ∉ power 4 A)
    (hx : x ∈ labels e node.remaining) (hxA : (x : ZMod e) ∈ A)
    (hxP : (x : ZMod e) ∉ decode e node.sums.one) :
    (x, extend e node.sums x) ∈ children e b node := by
  have hP : (decode e node.sums.one).card < A.card := by
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hnode.lower, fun h => hxP (by rwa [h])⟩
  have hr : rank e node.sums.one < rankCap e := by rw [← card_decode]; omega
  have hnew := hnode.sums.extend (lt_of_mem_labels hx)
  have hnewA : insert (x : ZMod e) (decode e node.sums.one) ⊆ A :=
    Finset.insert_subset_iff.mpr ⟨hxA, hnode.lower⟩
  have hd' : rank e (extend e node.sums x).two ≤ doubleCap e := by
    rw [← card_decode, hnew.two, power_two]
    exact (Finset.card_le_card (Finset.add_subset_add hnewA hnewA)).trans hd
  have hmiss' : (extend e node.sums x).four.testBit b = false := by
    by_contra hn
    have hm := (natCast_mem_decode hb).mpr (Bool.eq_true_of_not_eq_false hn)
    rw [hnew.four] at hm
    exact hmiss (power_mono hnewA 4 hm)
  have hle : ¬Nat.ble (rankCap e) (rank e node.sums.one) = true := by
    simpa [Nat.ble_eq] using not_le_of_gt hr
  simp only [children, hle, Bool.false_eq_true, ↓reduceIte]
  exact List.mem_filterMap.mpr ⟨x, hx, by simp [Nat.ble_eq, hd', hmiss']⟩

/-- A child's label is in the mask of the child labels. -/
private theorem child_mask_contains {kids : List (ℕ × Sums)} {p : ℕ × Sums}
    (h : p ∈ kids) (hr : ∀ x ∈ kids, x.1 < e) :
    (p.1 : ZMod e) ∈ decode e (maskOf (kids.map Prod.fst)) := by
  rw [decode_maskOf _ (by simpa only [List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] using hr)]
  exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.fst) h))

/-- Filtering out inadmissible single-label extensions leaves a pool containing all labels
of an admissible support outside the prefix. -/
theorem children_cover {node : Node} {A : Finset (ZMod e)}
    (hb : b < e) (hnode : Contains node A) (hRank : A.card ≤ rankCap e)
    (hd : (A + A).card ≤ doubleCap e) (hmiss : (b : ZMod e) ∉ power 4 A) :
    A ⊆ decode e node.sums.one ∪ decode e (maskOf ((children e b node).map Prod.fst)) := by
  intro z hz
  by_cases hzP : z ∈ decode e node.sums.one
  · exact Finset.mem_union_left _ hzP
  · have hr := (Finset.mem_union.mp (hnode.upper hz)).resolve_left hzP
    have hcast := ZMod.natCast_zmod_val z
    have hzlabel : z.val ∈ labels e node.remaining :=
      List.mem_filter.mpr ⟨List.mem_range.mpr z.val_lt, mem_decode.mp hr⟩
    have hk := child_mem_of_support hb hnode hRank hd hmiss hzlabel (by rwa [hcast])
      (by rwa [hcast])
    exact Finset.mem_union_right _
      (by rw [← hcast]; exact child_mask_contains hk (fun _ hx => child_fst_lt hx))

/-- Scanning the children in order either bounds the widths or reaches a covering node. -/
private theorem descend_or_bound_aux {node : Node} {A : Finset (ZMod e)} {a : ℝ}
    {w : ZMod e → ℝ}
    (hnode : Contains node A) (hw : WidthsHold A (b : ZMod e) a w) (ha : minimum ≤ a)
    (hneq : A ≠ decode e node.sums.one) (kids : List (ℕ × Sums))
    (hKids : ∀ p ∈ kids, p ∈ children e b node)
    (hcover : A ⊆ decode e node.sums.one ∪ decode e (maskOf (kids.map Prod.fst))) :
    (∑ z ∈ A, w z ≤ (e : ℝ) / 30) ∨ ∃ next ∈ descendants e kids, Contains next A := by
  induction kids with
  | nil =>
    exfalso
    apply hneq
    apply Finset.Subset.antisymm _ hnode.lower
    simpa [maskOf, decode_zero] using hcover
  | cons p kids ih =>
    rcases p with ⟨x, sums⟩
    let P := decode e node.sums.one
    let rest := decode e (maskOf (kids.map Prod.fst))
    have hhead := hKids (x, sums) List.mem_cons_self
    have hx : x < e := child_fst_lt hhead
    have hs := child_state hnode.sums hhead
    have hx' : decode e sums.one = insert (x : ZMod e) P := hs.one
    have hspan : A ⊆ decode e sums.one ∪ rest := by
      rw [hx']
      have hc : A ⊆ P ∪ ({(x : ZMod e)} ∪ rest) := by
        simpa only [P, rest, List.map_cons, maskOf, decode_or, decode_bit hx] using hcover
      intro z hz
      obtain hzP | hznew := Finset.mem_union.mp (hc hz)
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hzP)
      · obtain hzx | hzrest := Finset.mem_union.mp hznew
        · exact Finset.mem_union_left _
            (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hzx)))
        · exact Finset.mem_union_right _ hzrest
    simp only [descendants]
    split
    · rename_i hsite
      left
      have hcard := (Finset.card_le_card hspan).trans (Finset.card_union_le _ _)
      rw [card_decode, show rest.card = rank e (maskOf (kids.map Prod.fst)) from
        card_decode _] at hcard
      exact siteOK_sound hw ha hcard hsite
    · by_cases hxA : (x : ZMod e) ∈ A
      · right
        refine ⟨⟨sums, maskOf (kids.map Prod.fst)⟩, List.mem_cons_self, ?_⟩
        exact ⟨by rw [hx']; exact hs,
          by rw [hx']; exact Finset.insert_subset_iff.mpr ⟨hxA, hnode.lower⟩, hspan⟩
      · have hnext : A ⊆ P ∪ rest := by
          intro z hz
          obtain hzP | hzR := Finset.mem_union.mp (hspan hz)
          · rw [hx', Finset.mem_insert] at hzP
            exact Finset.mem_union_left _ (hzP.resolve_left fun h => hxA (h ▸ hz))
          · exact Finset.mem_union_right _ hzR
        rcases ih (fun q hq => hKids q (List.mem_cons_of_mem _ hq)) hnext with
          h | ⟨next, hn, hc⟩
        · exact Or.inl h
        · exact Or.inr ⟨next, List.mem_cons_of_mem _ hn, hc⟩

/-- If a support is larger than the prefix, the checked successor frontier still covers it
unless site counting already proves the bound. -/
theorem descend_or_bound {node : Node} {A : Finset (ZMod e)} {a : ℝ} {w : ZMod e → ℝ}
    (hb : b < e) (hnode : Contains node A) (hRank : A.card ≤ rankCap e)
    (hd : (A + A).card ≤ doubleCap e) (hmiss : (b : ZMod e) ∉ power 4 A)
    (hw : WidthsHold A (b : ZMod e) a w) (ha : minimum ≤ a)
    (hneq : A ≠ decode e node.sums.one) :
    (∑ z ∈ A, w z ≤ (e : ℝ) / 30) ∨ ∃ next ∈ descendants e (children e b node), Contains next A :=
  descend_or_bound_aux hnode hw ha hneq _ (fun _ h => h) (children_cover hb hnode hRank hd hmiss)

end Erdos361.Certificates.Row0Missing13.CensusKernel
