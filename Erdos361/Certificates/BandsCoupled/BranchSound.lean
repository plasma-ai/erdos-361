module

public import Erdos361.Certificates.BandsCoupled.StairSound

/-! # Soundness of a coupled branch

A passing branch bounds the rows of every spacing up to its trim by the band baseline: the
initial staircase covers the spacings up to its start, and the chain of cells covers the
spacings from the start to the trim. The checks of a branch may be split into separate
anchor heights, consecutive runs of the alternatives of each height, and consecutive segments
of cells.
-/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

open BandsScalar (real)

/-- A passing branch bounds the rows of every spacing up to its trim by the band baseline. -/
theorem sum_le_of_branchOK {m k : ℕ} (hk : 2 ≤ k) {A : NQ} {tp : Spec} {b : Branch}
    (hb : branchOK m k A tp b = true) {alt : NQ → Spec} {a : ℝ} {mass : ℕ → ℝ}
    (hmodel : CoupledModel m k tp alt a mass) (ha : 0 < a) (hA : a ≤ real A) :
    ∑ i ∈ Finset.range ⌊bandJoin k / a⌋₊, mass i ≤ bandBaseline k := by
  simp only [branchOK, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨ht, has⟩, hint⟩, hcells⟩ := hb
  rcases le_or_gt a (real b.start) with hs | hs
  · exact integralOK_sound hk ht has hint hmodel ha hs
  · exact (chainOK_sound hk (fun vs hvs => branchViews_realized (by omega) ht has
      hmodel.alt_mem hvs) hmodel ha hA b.start b.cells hs hcells).le

/-- The anchor heights of a branch pass one by one. -/
theorem anchorsOK_cons_of {m k : ℕ} {tp : Spec} {an : Anchor} {as : List Anchor}
    (h₁ : anchorsOK m k tp [an] = true) (h₂ : anchorsOK m k tp as = true) :
    anchorsOK m k tp (an :: as) = true := by
  simp only [anchorsOK, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h₁ ⊢
  exact ⟨h₁, h₂⟩

/-- Two runs of alternatives of one anchor height passing one after the other pass together. -/
theorem altsOK_append {m k : ℕ} {tp : Spec} {a : Anchor} {lo n₁ n₂ : ℕ}
    (h₁ : altsOK m k tp a lo n₁ = true) (h₂ : altsOK m k tp a (lo + n₁) n₂ = true) :
    altsOK m k tp a lo (n₁ + n₂) = true := by
  rw [altsOK, List.drop_drop.symm] at h₂
  rw [altsOK, List.take_add, List.all_append, Bool.and_eq_true]
  exact ⟨h₁, h₂⟩

/-- An anchor height passes when its conditions pass and all its alternatives pass. -/
theorem anchorsOK_single {m k n : ℕ} {tp : Spec} {a : Anchor} (hh : anchorHeadOK m k a = true)
    (hn : n = a.alts.length) (hs : altsOK m k tp a 0 n = true) :
    anchorsOK m k tp [a] = true := by
  subst hn
  rw [altsOK, List.drop_zero, List.take_of_length_le (by simp)] at hs
  simp only [anchorHeadOK, Bool.and_eq_true] at hh
  simp only [anchorsOK, anchorOK, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true]
  exact ⟨hh, hs⟩

/-- The chain of cells continues from the right end of its first cell. -/
theorem chainEnd_cons (lo : NQ) (c : Cell) (cs : List Cell) :
    chainEnd lo (c :: cs) = chainEnd c.hi cs := by
  cases cs with
  | nil => rfl
  | cons d ds =>
    cases h : (d :: ds).getLast? with
    | none => simp at h
    | some e => simp [chainEnd, List.getLast?_cons_cons, h]

/-- Two chains of cells passing to a common end and from it pass together. -/
theorem chainOK_append {m J k : ℕ} {tp : Spec} {views : List (List View)} {low A A₁ : NQ}
    {cs₂ : List Cell} :
    ∀ (lo : NQ) (cs₁ : List Cell), chainOK m J k tp views low A₁ lo cs₁ = true →
      chainOK m J k tp views low A (chainEnd lo cs₁) cs₂ = true →
      chainOK m J k tp views low A lo (cs₁ ++ cs₂) = true
  | lo, [], _, h₂ => h₂
  | lo, c :: cs, h₁, h₂ => by
    rw [chainEnd_cons] at h₂
    simp only [chainOK, Bool.and_eq_true, List.cons_append] at h₁ ⊢
    exact ⟨h₁.1, chainOK_append c.hi cs h₁.2 h₂⟩

/-- Two segments of cells passing to a common end and from it pass together. -/
theorem cellsOK_append {m k : ℕ} {A A₁ : NQ} {tp : Spec} {b : Branch} {lo mid : NQ}
    {cs₁ cs₂ : List Cell} (h₁ : cellsOK m k A₁ tp b lo cs₁ = true) (hmid : chainEnd lo cs₁ = mid)
    (h₂ : cellsOK m k A tp b mid cs₂ = true) : cellsOK m k A tp b lo (cs₁ ++ cs₂) = true := by
  subst hmid
  exact chainOK_append lo cs₁ h₁ h₂

/-- A branch passes when its tables, anchor heights, staircase and cells pass. -/
theorem branchOK_of_parts {m k : ℕ} {A : NQ} {tp : Spec} {b : Branch}
    (ht : tablesOK m k tp b = true) (has : anchorsOK m k tp b.anchors = true)
    (hint : integralOK m k tp b = true) (hc : cellsOK m k A tp b b.start b.cells = true) :
    branchOK m k A tp b = true := by
  simp only [branchOK, ht, has, hint, hc, Bool.and_self]

/-- Literal equality of lists of projection bounds is equality. -/
theorem specsSame_eq : ∀ {ps qs : List Spec}, specsSame ps qs = true → ps = qs
  | [], [], _ => rfl
  | .scalar c s :: ps, .scalar c' s' :: qs, h => by
    simp only [specsSame, Spec.same, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h⟩ := h
    rcases c with ⟨c₁, c₂⟩
    rcases c' with ⟨c₁', c₂'⟩
    rcases s with ⟨s₁, s₂⟩
    rcases s' with ⟨s₁', s₂'⟩
    simp only at h₁ h₂ h₃ h₄
    subst h₁ h₂ h₃ h₄
    rw [specsSame_eq h]
  | .fixed d j :: ps, .fixed d' j' :: qs, h => by
    simp only [specsSame, Spec.same, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨h₁, h₂⟩, h⟩ := h
    subst h₁ h₂
    rw [specsSame_eq h]
  | [], _ :: _, h => by simp [specsSame] at h
  | _ :: _, [], h => by simp [specsSame] at h
  | .scalar _ _ :: _, .fixed _ _ :: _, h => by simp [specsSame, Spec.same] at h
  | .fixed _ _ :: _, .scalar _ _ :: _, h => by simp [specsSame, Spec.same] at h

/-- Every top alternative of a band has a passing branch when the listed tops are the top
alternatives and every listed branch passes. -/
theorem exists_branchOK {m k : ℕ} {A : NQ} {pairs : List (Spec × Branch)}
    (hs : specsSame (topSpecs m k) (pairs.map Prod.fst) = true)
    (hb : ∀ q ∈ pairs, branchOK m k A q.1 q.2 = true) :
    ∀ tp ∈ topSpecs m k, ∃ b, branchOK m k A tp b = true := by
  intro tp htp
  rw [specsSame_eq hs] at htp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp htp
  exact ⟨q.2, hb q hq⟩

end Erdos361.Certificates.BandsCoupled
