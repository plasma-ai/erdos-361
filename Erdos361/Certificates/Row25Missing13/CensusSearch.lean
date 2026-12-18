module

public import Erdos361.Certificates.Row0Missing13.CensusSearch
public import Erdos361.Certificates.Row25Missing13.CensusMatching

/-! # Coverage of the increasing-label search on the moving row -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.Row25Missing13.CensusKernel

open Row0Missing13.CensusKernel (Sums Node labels maskOf rank extend children Contains Represents
  decode card_decode decode_bit decode_maskOf decode_or decode_zero lt_of_mem_labels
  children_cover rankCap doubleCap power)

variable {e b : ℕ} [NeZero e] {s : ℝ}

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

/-- Scanning the children in order either bounds the widths or reaches a covering node. -/
private theorem descend_or_bound_aux {node : Node} {A : Finset (ZMod e)} {a : ℝ}
    {w : ZMod e → ℝ} (hlo : 41 / 180 ≤ s) (hhi : s ≤ 47 / 200)
    (hnode : Contains node A) (hw : WidthsHold s A (b : ZMod e) a w) (ha : minimum ≤ a)
    (hneq : A ≠ decode e node.sums.one) (kids : List (ℕ × Sums))
    (hKids : ∀ p ∈ kids, p ∈ children e b node)
    (hcover : A ⊆ decode e node.sums.one ∪ decode e (maskOf (kids.map Prod.fst))) :
    (∑ z ∈ A, w z ≤ e * bound s) ∨ ∃ next ∈ descendants e kids, Contains next A := by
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
      exact siteOK_sound hlo hhi hw ha hcard hsite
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
    (hlo : 41 / 180 ≤ s) (hhi : s ≤ 47 / 200)
    (hb : b < e) (hnode : Contains node A) (hRank : A.card ≤ rankCap e)
    (hd : (A + A).card ≤ doubleCap e) (hmiss : (b : ZMod e) ∉ power 4 A)
    (hw : WidthsHold s A (b : ZMod e) a w) (ha : minimum ≤ a)
    (hneq : A ≠ decode e node.sums.one) :
    (∑ z ∈ A, w z ≤ e * bound s) ∨
      ∃ next ∈ descendants e (children e b node), Contains next A :=
  descend_or_bound_aux hlo hhi hnode hw ha hneq _ (fun _ h => h)
    (children_cover hb hnode hRank hd hmiss)

end Erdos361.Certificates.Row25Missing13.CensusKernel
