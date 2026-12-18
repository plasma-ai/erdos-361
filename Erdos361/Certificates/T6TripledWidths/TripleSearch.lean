module

public import Erdos361.Certificates.T6TripledWidths.CoreCoverage
public import Erdos361.Certificates.T6Order50.FastBits
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
import Erdos361.Certificates.Dense.Sound
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! # A bit-mask search for cores omitting a tripled target

The search adds labels in increasing order and keeps a mask of the residues that can no
longer join the support. Each new label marks the residues completing a triple with it in
constant time per support element, so a node costs one bit read per candidate label.
-/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.T6TripledWidths

open T6Order50 (readBit markBit readBit_eq_testBit testBit_markBit)

/-- A residue is blocked beside a support when a triple of it with two members of zero,
itself and the support reaches the target. -/
def Blocked (d b : ℕ) (xs : List ℕ) (x : ℕ) : Prop :=
  ∃ y ∈ 0 :: x :: xs, ∃ z ∈ 0 :: x :: xs, (x + y + z) % d = b

/-- Set the binary digits listed. -/
def markList (l : List ℕ) (bits : ℕ) : ℕ := l.foldr (fun x m => markBit m x) bits

/-- The residues `x` below `d` with `2 * x` congruent to `s`, for `s < d`. -/
def halves (d s : ℕ) : List ℕ :=
  if d % 2 = 0 then (if s % 2 = 0 then [s / 2, s / 2 + d / 2] else []) else [s * ((d + 1) / 2) % d]

/-- Mark the residues blocked by the new label `r`: those completing `r` and a support element,
including zero and `r`, and those whose double completes `r`. -/
def extendBits (d b r : ℕ) (xs : List ℕ) (bits : ℕ) : ℕ :=
  markList ((0 :: r :: xs).map fun z => (b + (d - r) + (d - z)) % d)
    (markList (halves d ((b + (d - r)) % d)) bits)

/-- The residues blocked beside the empty support. -/
def initBits (d b : ℕ) : ℕ :=
  markList ((List.range d).filter fun x => x % d == b || 2 * x % d == b || 3 * x % d == b) 0

/-- Check the leaf predicate on every reversed support reachable with `left` more labels, each
at least `next` and below `d`. -/
def tripleSearch (d b : ℕ) (leaf : List ℕ → Bool) : ℕ → ℕ → List ℕ → ℕ → Bool
  | 0, _, xs, _ => leaf xs
  | left + 1, next, xs, bits =>
    (List.range' next (d - next)).all fun r =>
      readBit bits r || tripleSearch d b leaf left (r + 1) (r :: xs) (extendBits d b r xs bits)

/-- The children of a node with labels `lo, ..., lo + n - 1`, for splitting a search into
separately checked blocks. -/
def childrenFrom (d b : ℕ) (leaf : List ℕ → Bool) (left : ℕ) (xs : List ℕ) (bits lo n : ℕ) : Bool :=
  (List.range' lo n).all fun r =>
    readBit bits r || tripleSearch d b leaf left (r + 1) (r :: xs) (extendBits d b r xs bits)

/-- A search node is the block of all its children. -/
theorem tripleSearch_of_children {d b : ℕ} {leaf : List ℕ → Bool} {left next : ℕ} {xs : List ℕ}
    {bits : ℕ} (h : childrenFrom d b leaf left xs bits next (d - next) = true) :
    tripleSearch d b leaf (left + 1) next xs bits = true :=
  h

/-- Two adjacent blocks of children combine. -/
theorem childrenFrom_split {d b : ℕ} {leaf : List ℕ → Bool} {left : ℕ} {xs : List ℕ} {bits lo : ℕ}
    (m n : ℕ) (h₁ : childrenFrom d b leaf left xs bits lo m = true)
    (h₂ : childrenFrom d b leaf left xs bits (lo + m) n = true) :
    childrenFrom d b leaf left xs bits lo (m + n) = true := by
  rw [childrenFrom, ← List.range'_append, List.all_append, Bool.and_eq_true]
  exact ⟨h₁, by simpa only [childrenFrom, Nat.one_mul] using h₂⟩

/-- A block of one child holds when its subtree is checked. -/
theorem childrenFrom_one {d b : ℕ} {leaf : List ℕ → Bool} {left : ℕ} {xs : List ℕ} {bits lo : ℕ}
    (h : tripleSearch d b leaf left (lo + 1) (lo :: xs) (extendBits d b lo xs bits) = true) :
    childrenFrom d b leaf left xs bits lo 1 = true := by
  simp [childrenFrom, h]

/-- A marked digit was set before or is listed. -/
theorem testBit_markList (l : List ℕ) (bits i : ℕ) :
    (markList l bits).testBit i = true ↔ bits.testBit i = true ∨ i ∈ l := by
  induction l with
  | nil => simp [markList]
  | cons x l ih =>
    change (markBit (markList l bits) x).testBit i = true ↔ _
    rw [testBit_markBit, Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (rfl | h | h) <;> simp_all
    · rintro (h | rfl | h) <;> simp_all

private theorem halves_spec {d s x : ℕ} (hs : s < d) (hx : x ∈ halves d s) : 2 * x % d = s := by
  unfold halves at hx
  split_ifs at hx with hd hs₂
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [show 2 * (s / 2) = s by omega, Nat.mod_eq_of_lt hs]
    · rw [show 2 * (s / 2 + d / 2) = s + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
  · simp at hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    rw [Nat.mul_mod_mod, ← Nat.mul_assoc, Nat.mul_comm 2 s, Nat.mul_assoc,
      show 2 * ((d + 1) / 2) = d + 1 by omega, Nat.mul_succ, Nat.add_mod, Nat.mul_mod_left,
      Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hs]

/-- Blocked residues stay blocked beside a larger support. -/
theorem Blocked.cons {d b x r : ℕ} {xs : List ℕ} (h : Blocked d b xs x) : Blocked d b (r :: xs) x := by
  obtain ⟨y, hy, z, hz, he⟩ := h
  have hsub : 0 :: x :: xs ⊆ 0 :: x :: r :: xs := by
    intro w hw
    simp only [List.mem_cons] at hw ⊢
    tauto
  exact ⟨y, hsub hy, z, hsub hz, he⟩

/-- The extended mask marks only blocked residues. -/
theorem extendBits_blocked {d b r : ℕ} {xs : List ℕ} {bits : ℕ} (hb : b < d) (hr : r < d)
    (hxs : ∀ z ∈ xs, z < d) (hbits : ∀ x, bits.testBit x = true → Blocked d b xs x) (x : ℕ)
    (hx : (extendBits d b r xs bits).testBit x = true) : Blocked d b (r :: xs) x := by
  rw [extendBits, testBit_markList, testBit_markList] at hx
  rcases hx with (hx | hx) | hx
  · exact (hbits x hx).cons
  · have h2 := halves_spec (Nat.mod_lt _ (by omega)) hx
    refine ⟨x, by simp, r, by simp, ?_⟩
    have hmod : (x + x + r) % d = (2 * x % d + r) % d := by
      rw [Nat.add_mod (2 * x % d), Nat.mod_mod, ← Nat.add_mod, two_mul]
    rw [hmod, h2, Nat.mod_add_mod, show b + (d - r) + r = b + d by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hb]
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    have hzd : z ≤ d := by
      simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · omega
      · omega
      · exact (hxs z hz).le
    refine ⟨r, by simp, z, ?_, ?_⟩
    · simp only [List.mem_cons] at hz ⊢
      tauto
    · rw [Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show b + (d - r) + (d - z) + (r + z) = b + d + d by omega, Nat.add_mod_right,
        Nat.add_mod_right, Nat.mod_eq_of_lt hb]

/-- The initial mask marks only blocked residues. -/
theorem initBits_blocked {d b : ℕ} (x : ℕ) (hx : (initBits d b).testBit x = true) : Blocked d b [] x := by
  rw [initBits, testBit_markList] at hx
  rcases hx with hx | hx
  · simp at hx
  · obtain ⟨-, hx⟩ := List.mem_filter.mp hx
    simp only [Bool.or_eq_true, beq_iff_eq] at hx
    rcases hx with (h | h) | h
    · exact ⟨0, by simp, 0, by simp, by simpa using h⟩
    · exact ⟨x, by simp, 0, by simp, by rw [← h]; ring_nf⟩
    · exact ⟨x, by simp, x, by simp, by rw [← h]; ring_nf⟩

/-- The search reaches every admissible increasing completion of the current support. -/
theorem tripleSearch_complete {d b : ℕ} {leaf : List ℕ → Bool} (hb : b < d) :
    ∀ (ys : List ℕ) (next : ℕ) (xs : List ℕ) (bits : ℕ),
      tripleSearch d b leaf ys.length next xs bits = true →
      (∀ x, bits.testBit x = true → Blocked d b xs x) → (∀ z ∈ xs, z < d) →
      ys.Pairwise (· < ·) → (∀ y ∈ ys, next ≤ y ∧ y < d) →
      (∀ x ∈ 0 :: (ys.reverse ++ xs), ∀ y ∈ 0 :: (ys.reverse ++ xs),
        ∀ z ∈ 0 :: (ys.reverse ++ xs), (x + y + z) % d ≠ b) →
      leaf (ys.reverse ++ xs) = true := by
  intro ys
  induction ys with
  | nil => intro _ xs _ h _ _ _ _ _; simpa [tripleSearch] using h
  | cons y ys ih =>
    intro next xs bits hsearch hbits hxs hsort hrange hmiss
    rw [List.pairwise_cons] at hsort
    obtain ⟨hy₀, hy₁⟩ := hrange y (by simp)
    have he : (y :: ys).reverse ++ xs = ys.reverse ++ y :: xs := by simp
    rw [he] at hmiss ⊢
    simp only [List.length_cons, tripleSearch, List.all_eq_true] at hsearch
    have hchild := hsearch y (List.mem_range'_1.mpr ⟨hy₀, by omega⟩)
    have hmem (w : ℕ) (hw : w ∈ 0 :: y :: xs) : w ∈ 0 :: (ys.reverse ++ y :: xs) := by
      simp only [List.mem_cons, List.mem_append, List.mem_reverse] at hw ⊢
      tauto
    have hfree : readBit bits y = false := by
      rw [readBit_eq_testBit]
      cases h : bits.testBit y with
      | false => rfl
      | true =>
        obtain ⟨u, hu, v, hv, huv⟩ := hbits y h
        exact (hmiss y (hmem y (by simp)) u (hmem u hu) v (hmem v hv) huv).elim
    rw [hfree, Bool.false_or] at hchild
    refine ih (y + 1) (y :: xs) _ hchild (extendBits_blocked hb hy₁ hxs hbits) ?_ hsort.2
      (fun z hz => ⟨hsort.1 z hz, (hrange z (by simp [hz])).2⟩) hmiss
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hy₁
    · exact hxs z hz

/-- From the root, the search reaches every admissible increasing support of the given size. -/
theorem tripleSearch_root {d b k : ℕ} {leaf : List ℕ → Bool} (hb : b < d)
    (hcheck : tripleSearch d b leaf k 1 [] (initBits d b) = true) {l : List ℕ} (hlen : l.length = k)
    (hsort : l.Pairwise (· < ·)) (hlabels : ∀ x ∈ l, 0 < x ∧ x < d)
    (hmiss : ∀ x ∈ 0 :: l, ∀ y ∈ 0 :: l, ∀ z ∈ 0 :: l, (x + y + z) % d ≠ b) :
    leaf l.reverse = true := by
  subst k
  have hmem (w : ℕ) (hw : w ∈ 0 :: (l.reverse ++ [])) : w ∈ 0 :: l := by simpa using hw
  have h := tripleSearch_complete hb l 1 [] _ hcheck (fun x hx => initBits_blocked x hx) (by simp)
    hsort (fun y hy => by have := hlabels y hy; omega)
    (fun x hx y hy z hz => hmiss x (hmem x hx) y (hmem y hy) z (hmem z hz))
  simpa using h

/-- The residues of all triple sums of a list, as a bit mask. -/
def tripleBits (d : ℕ) (C : List ℕ) : ℕ :=
  markList (C.flatMap fun x => C.flatMap fun y => C.map fun z => (x + y + z) % d) 0

/-- Some positive translation below `d` maps the triple sums into themselves. -/
def periodicTriple (d : ℕ) (C : List ℕ) : Bool :=
  (List.range' 1 (d - 1)).any fun j => (List.range d).all fun x =>
    !readBit (tripleBits d C) x || readBit (tripleBits d C) ((x + j) % d)

/-- The residues below `d` prime to `d`. -/
def unitsOf (d : ℕ) : List ℕ := (List.range d).filter fun u => Nat.gcd u d == 1

/-- Two lists have the same members. -/
def sameSet (l m : List ℕ) : Bool := l.all m.contains && m.all l.contains

/-- A unit carries the core and its target to a listed key. -/
def keyMatch (d t : ℕ) (C : List ℕ) : Bool :=
  knownKeys.any fun c => c.order == d && (unitsOf d).any fun w =>
    c.target == w * t % d && sameSet c.support (C.map fun z => w * z % d)

/-- A searched core has periodic triple sums or is a unit image of a listed key. -/
def compositeLeaf (d t : ℕ) (xs : List ℕ) : Bool := periodicTriple d (0 :: xs) || keyMatch d t (0 :: xs)

/-- Every core of `k + 1` residues omitting `t` from its triple sums is accounted for. -/
def coreSearch (d t k : ℕ) : Bool := tripleSearch d t (compositeLeaf d t) k 1 [] (initBits d t)

/-- Reading the triple-sum mask. -/
theorem testBit_tripleBits (d : ℕ) (C : List ℕ) (m : ℕ) :
    (tripleBits d C).testBit m = true ↔ ∃ x ∈ C, ∃ y ∈ C, ∃ z ∈ C, (x + y + z) % d = m := by
  rw [tripleBits, testBit_markList]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_flatMap, List.mem_map]

private theorem toFinset_eq_of_sameSet {l m : List ℕ} (h : sameSet l m = true) : l.toFinset = m.toFinset := by
  simp only [sameSet, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  ext x
  simp only [List.mem_toFinset]
  exact ⟨h.1 x, h.2 x⟩

/-- Transfer the checked search to a core in the cyclic group: its triple sums are periodic,
or a unit carries it and its target to a listed key. -/
theorem coverSearch {d t k : ℕ} [NeZero d] (hcheck : coreSearch d t k = true) (ht : t < d)
    {C : Finset (ZMod d)} (hcard : C.card = k + 1) (hzero : 0 ∈ C) (hmiss : (t : ZMod d) ∉ C + C + C)
    (haper : ∀ g : ZMod d, g +ᵥ (C + C + C) = C + C + C → g = 0) :
    ∃ c ∈ knownKeys, ∃ w : ℕ, c.order = d ∧ IsUnit (w : ZMod d) ∧ (c.target : ZMod d) = w * t ∧
      c.support.toFinset.image (Nat.cast : ℕ → ZMod d) = C.image ((w : ZMod d) * ·) := by
  classical
  let F := C.image ZMod.val
  let l := (F.erase 0).sort (· ≤ ·)
  have hF₀ : (0 : ℕ) ∈ F := Finset.mem_image.mpr ⟨0, hzero, ZMod.val_zero⟩
  have hlist : (0 :: l).toFinset = F := by
    rw [List.toFinset_cons, Finset.sort_toFinset, Finset.insert_erase hF₀]
  have hcardF : F.card = k + 1 := (Finset.card_image_of_injective _ (ZMod.val_injective d)).trans hcard
  have hlen : l.length = k := by
    rw [Finset.length_sort, Finset.card_erase_of_mem hF₀, hcardF]
    omega
  have hlabels (r : ℕ) (hr : r ∈ l) : 0 < r ∧ r < d := by
    obtain ⟨hne, hrF⟩ := Finset.mem_erase.mp ((Finset.mem_sort _).mp hr)
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hrF
    exact ⟨Nat.pos_of_ne_zero hne, w.val_lt⟩
  let L := 0 :: l.reverse
  have hL (r : ℕ) : r ∈ L ↔ r ∈ F := by
    rw [← hlist, List.mem_toFinset]
    simp [L]
  have hval (x : ZMod d) : x ∈ C ↔ x.val ∈ L := by
    rw [hL]
    exact ⟨fun h => Finset.mem_image_of_mem _ h, fun h => by
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
      rwa [← ZMod.val_injective d he]⟩
  have hcast (r : ℕ) (hr : r ∈ L) : (r : ZMod d) ∈ C := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ((hL r).mp hr)
    simpa only [ZMod.natCast_zmod_val] using hy
  have hbad (x : ℕ) (hx : x ∈ 0 :: l) (y : ℕ) (hy : y ∈ 0 :: l) (z : ℕ) (hz : z ∈ 0 :: l) :
      (x + y + z) % d ≠ t := by
    have hm (w : ℕ) (hw : w ∈ 0 :: l) : (w : ZMod d) ∈ C := hcast w (by simpa [L] using hw)
    intro h
    have hc := congrArg (fun n : ℕ => (n : ZMod d)) h
    simp only [ZMod.natCast_mod, Nat.cast_add] at hc
    exact hmiss (Finset.mem_add.mpr ⟨(x : ZMod d) + y,
      Finset.mem_add.mpr ⟨x, hm x hx, y, hm y hy, rfl⟩, z, hm z hz, hc⟩)
  have hleaf := tripleSearch_root ht hcheck hlen (Dense.sort_pairwise _) hlabels hbad
  have hT (m : ℕ) (hm : m < d) : (tripleBits d L).testBit m = true ↔ (m : ZMod d) ∈ C + C + C := by
    rw [testBit_tripleBits]
    constructor
    · rintro ⟨x, hx, y, hy, z, hz, rfl⟩
      simp only [ZMod.natCast_mod, Nat.cast_add]
      exact Finset.mem_add.mpr ⟨(x : ZMod d) + y,
        Finset.mem_add.mpr ⟨x, hcast x hx, y, hcast y hy, rfl⟩, z, hcast z hz, rfl⟩
    · intro h
      obtain ⟨s, hs, z, hz, hsz⟩ := Finset.mem_add.mp h
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hs
      refine ⟨x.val, (hval x).mp hx, y.val, (hval y).mp hy, z.val, (hval z).mp hz, ?_⟩
      rw [← ZMod.val_natCast_of_lt hm, ← hsz, ZMod.val_add, ZMod.val_add, Nat.mod_add_mod]
  rcases Bool.or_eq_true _ _ |>.mp hleaf with hper | hkey
  · exfalso
    obtain ⟨j, hj, hall⟩ := List.any_eq_true.mp hper
    obtain ⟨hj₀, hj₁⟩ := List.mem_range'_1.mp hj
    let T := C + C + C
    have hsub : (j : ZMod d) +ᵥ T ⊆ T := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.mp hz
      have hy' := (hT y.val y.val_lt).mpr (by simpa only [ZMod.natCast_zmod_val] using hy)
      have hstep := List.all_eq_true.mp hall y.val (List.mem_range.mpr y.val_lt)
      rw [readBit_eq_testBit, readBit_eq_testBit, hy', Bool.not_true, Bool.false_or] at hstep
      have hmem := (hT _ (Nat.mod_lt _ (NeZero.pos d))).mp hstep
      rw [vadd_eq_add, add_comm]
      simpa only [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val] using hmem
    have heq : (j : ZMod d) +ᵥ T = T :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [← Finset.image_vadd]
        exact (Finset.card_image_of_injective _ fun x y (h : (j : ZMod d) + x = j + y) => add_left_cancel h).ge)
    have hz := (ZMod.natCast_eq_zero_iff j d).mp (haper _ heq)
    have := Nat.le_of_dvd hj₀ hz
    omega
  · obtain ⟨c, hc, hdata⟩ := List.any_eq_true.mp hkey
    simp only [Bool.and_eq_true, beq_iff_eq] at hdata
    obtain ⟨ho, hw⟩ := hdata
    obtain ⟨w, hwU, hwd⟩ := List.any_eq_true.mp hw
    simp only [Bool.and_eq_true, beq_iff_eq] at hwd
    obtain ⟨htgt, hsame⟩ := hwd
    have hcop : Nat.Coprime w d := by
      simpa [unitsOf] using (List.mem_filter.mp hwU).2
    refine ⟨c, hc, w, ho, (ZMod.unitOfCoprime w hcop).isUnit, ?_, ?_⟩
    · rw [htgt, ZMod.natCast_mod, Nat.cast_mul]
    · have himg : L.toFinset.image (Nat.cast : ℕ → ZMod d) = C := by
        ext x
        simp only [Finset.mem_image, List.mem_toFinset]
        constructor
        · rintro ⟨r, hr, rfl⟩
          exact hcast r hr
        · intro hx
          exact ⟨x.val, (hval x).mp hx, ZMod.natCast_zmod_val x⟩
      rw [toFinset_eq_of_sameSet hsame, ← himg, Finset.image_image]
      ext x
      simp only [Finset.mem_image, List.mem_toFinset, List.mem_map, Function.comp_apply]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, by simp [ZMod.natCast_mod]⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, ⟨z, hz, rfl⟩, by simp [ZMod.natCast_mod]⟩

end Erdos361.Certificates.T6TripledWidths
