module

public import Erdos361.Certificates.LowBandsDense.Band5Transport.Sound

/-! # Exhaustive support enumeration for the transport certificates -/

@[expose] public section

namespace Erdos361.Certificates.Band5Transport

/-- A support of size three or four, listed in increasing label order. -/
def Support (p : ℕ) (A : List ℕ) : Prop :=
  ∃ B, A = 0 :: B ∧ (B.length = 2 ∨ B.length = 3) ∧
    B.Pairwise (· < ·) ∧ ∀ i ∈ B, 0 < i ∧ i < p

/-- An anchor support containing its dense label and missing the shifted triple. -/
def Actual (p : ℕ) (A : List ℕ) (r : ℕ) : Prop :=
  Support p A ∧ r ∈ A ∧ ¬ Completes p A (2 * r) 0

/-- An eligible support before or after the anchor. -/
def Eligible (p : ℕ) (A : List ℕ) (r : ℕ) (restricted : Bool) : Prop :=
  if restricted then Support p A ∧ ∃ B, Actual p B r ∧ A ⊆ B else Actual p A r

/-- Enumerate all increasing lists of two or three positive labels. -/
def supportLists (p : ℕ) : List (List ℕ) :=
  (List.range p).flatMap fun i =>
    if i = 0 then [] else
      (List.range p).flatMap fun j =>
        if i < j then [0, i, j] :: ((List.range p).filterMap fun k =>
          if j < k then some [0, i, j, k] else none)
        else []

private theorem support_mem {p : ℕ} {A : List ℕ} (h : Support p A) : A ∈ supportLists p := by
  obtain ⟨B, rfl, hlen, hsorted, hb⟩ := h
  rcases B with _ | ⟨i, B⟩
  · simp at hlen
  rcases B with _ | ⟨j, B⟩
  · simp at hlen
  have hi := hb i (by simp)
  have hj := hb j (by simp)
  have hij := (List.pairwise_cons.mp hsorted).1 j (by simp)
  unfold supportLists
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_range.mpr hi.2, ?_⟩
  rw [ite_eq_right hi.1.ne']
  apply List.mem_flatMap.mpr
  refine ⟨j, List.mem_range.mpr hj.2, ?_⟩
  rw [ite_eq_left hij]
  rcases B with _ | ⟨k, B⟩
  · simp
  have hk := hb k (by simp)
  have hjk := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 k (by simp)
  have hB : B = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp only [List.length_cons] at hlen
    omega
  subst B
  apply List.mem_cons_of_mem
  exact List.mem_filterMap.mpr ⟨k, List.mem_range.mpr hk.2, ite_eq_left hjk⟩

/-- The checked anchor test is exactly the physical no-completion hypothesis. -/
private theorem completes_iff {p i j : ℕ} {A : List ℕ} :
    completes p A i j = true ↔ Completes p A i j := by
  simp [completes, Completes, List.any_eq_true]

/-- Ordered support and dense-label pairs at the anchor. -/
def actualPairs (p : ℕ) : List (List ℕ × ℕ) :=
  (supportLists p).flatMap fun A =>
    (A.filter fun r => !completes p A (2 * r) 0).map fun r => (A, r)

/-- The eligible pairs for a segment. Restrictions preserve the anchor donor. -/
def eligiblePairs (p : ℕ) (restricted : Bool) : List (List ℕ × ℕ) :=
  if restricted then
    let supports := supportLists p
    (actualPairs p).flatMap fun (B, r) =>
      (supports.filter fun A => A.all B.contains).map fun A => (A, r)
  else actualPairs p

private theorem actual_mem {p r : ℕ} {A : List ℕ} (h : Actual p A r) :
    (A, r) ∈ actualPairs p := by
  apply List.mem_flatMap.mpr
  refine ⟨A, support_mem h.1, List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨h.2.1, ?_⟩, rfl⟩⟩
  have hmiss : completes p A (2 * r) 0 = false := by
    cases htest : completes p A (2 * r) 0 with
    | false => rfl
    | true => exact (h.2.2 (completes_iff.mp htest)).elim
  simp [hmiss]

private theorem eligible_mem {p r : ℕ} {A : List ℕ} {restricted : Bool}
    (h : Eligible p A r restricted) : (A, r) ∈ eligiblePairs p restricted := by
  cases restricted with
  | false => exact actual_mem h
  | true =>
    obtain ⟨hA, B, hB, hsub⟩ := h
    unfold eligiblePairs
    dsimp
    apply List.mem_flatMap.mpr
    refine ⟨(B, r), actual_mem hB, List.mem_map.mpr ⟨A, List.mem_filter.mpr ⟨
      support_mem hA, ?_⟩, rfl⟩⟩
    rw [List.all_eq_true]
    exact fun i hi => List.contains_iff_mem.mpr (hsub hi)

/-- A transport tree with its support and donor label. -/
abbrev Entry := (List ℕ × ℕ) × Tree

/-- Check all the stored trees, then check that every eligible pair occurs. -/
def entriesOK (p : ℕ) (seg : Segment) (entries : List Entry) : Bool :=
  entries.all (fun ((A, r), tree) => treeOK p A r seg [] [] tree) &&
  (eligiblePairs p seg.restricted).all (fun pair => (entries.map Prod.fst).contains pair)

/-- A checked segment bounds any eligible solution of its physical inequalities. -/
theorem entriesOK_sound {p r : ℕ} {A : List ℕ} {seg : Segment} {s : ℝ}
    {m z : ℕ → ℝ} {entries : List Entry}
    (hc : entriesOK p seg entries = true) (he : Eligible p A r seg.restricted)
    (hs : (seg.lo : ℝ) ≤ s) (ht : s ≤ (seg.hi : ℝ))
    (hp : Physical p A r s (seg.top s) m z) :
    (A.map m).sum ≤ (seg.slope : ℝ) * s + (seg.intercept : ℝ) := by
  simp only [entriesOK, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc
  obtain ⟨⟨⟨B, t⟩, tree⟩, hm, heq⟩ := List.mem_map.mp (hc.2 _ (eligible_mem he))
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  exact treeOK_sound (hc.1 ((B, t), tree) hm) hs ht hp (by simp) (by simp)

end Erdos361.Certificates.Band5Transport
