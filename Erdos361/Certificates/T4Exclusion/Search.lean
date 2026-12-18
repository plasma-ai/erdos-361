module

public import Erdos361.Certificates.T4Exclusion.Checker
public import Erdos361.Certificates.T4Receivers.PairCensusSound
import Mathlib.Tactic.Abel

/-! # Pruned search for literal exclusions of half-word pairs

The level checks of `Checker.lean` list every set at each size. For larger orders, this
search walks the sets `V ∋ 0` in increasing label order, keeping
the masks of `V`, `V + V` and their reflections in the target `t`, and prunes a branch once
`(V + V) + (V + V)` contains `t`, which every larger set inherits. At each set of a final size
it walks the sets `U ∋ 0` inside `V` of the complementary size and checks that `X + X`
contains `t` for `X = (U + U) + (V + V)`, or that `X` has the wrong size for an allowed pair. -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.T4Exclusion

open T4Receivers (rotate maskSet mem_maskSet maskSet_or maskSet_oneBit maskSet_rotate
  insert_double)

/-- The label of `t - r` modulo `e`. -/
def mirrorAt (e t r : ℕ) : ℕ := Nat.mod (Nat.sub (Nat.add e t) (Nat.mod r e)) e

/-- A support, its reflection in the target, its double, and the reflection of the double. -/
structure State where
  /-- The support. -/
  support : ℕ
  /-- The reflection of the support. -/
  reflected : ℕ
  /-- The double sumset. -/
  doubled : ℕ
  /-- The reflection of the double sumset. -/
  reflectedDouble : ℕ

/-- The masks of the support `{0}`. -/
def initialState (e t : ℕ) : State := ⟨1, 2 ^ mirrorAt e t 0, 1, 2 ^ mirrorAt e t 0⟩

/-- Insert one label and add its pairs to the double sumset. -/
def addLabel (e t r : ℕ) (st : State) : State :=
  ⟨Nat.lor st.support (2 ^ r), Nat.lor st.reflected (2 ^ mirrorAt e t r),
    Nat.lor (Nat.lor st.doubled (rotate e r st.support)) (2 ^ Nat.mod (Nat.mul 2 r) e),
    Nat.lor (Nat.lor st.reflectedDouble (rotate e (Nat.sub e r) st.reflected))
      (2 ^ mirrorAt e t (Nat.mul 2 r))⟩

/-- The fourfold sumset misses the target. -/
def keep (e : ℕ) (st : State) : Bool :=
  Nat.beq (Nat.mod (Nat.land st.doubled st.reflectedDouble) (2 ^ e)) 0

/-- The cyclic sumset of two masks. -/
def maskSum (e a b : ℕ) : ℕ :=
  (List.range e).foldr (fun i acc => cond (a.testBit i) (Nat.lor (rotate e i b) acc) acc) 0

/-- The sumset of a mask with itself contains the target. -/
def hitMask (e t x : ℕ) : Bool :=
  (List.range e).any fun i => x.testBit i && x.testBit (mirrorAt e t i)

/-- The number of labels in a mask. -/
def countMask (e x : ℕ) : ℕ := ((List.range e).filter x.testBit).length

/-- The half-word sum of the masks `u` and `d = V + V` hits the target, or its size is outside
`[lo, (e - f)/2]`. -/
def pairOK (e t lo f u d : ℕ) : Bool :=
  let X := maskSum e (maskSum e u u) d
  hitMask e t X || !(Nat.ble lo (countMask e X) && Nat.ble (2 * countMask e X + f) e)

/-- Every way to add `r` labels of `V` from `next` on to the mask `u` passes `pairOK`. -/
def pairsOK (e t lo f : ℕ) (V : List ℕ) (d : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, u, _ => pairOK e t lo f u d
  | r + 1, u, next =>
    V.all fun c => Nat.blt c next || pairsOK e t lo f V d r (Nat.lor u (2 ^ c)) (c + 1)

/-- At a support of a final size, every short set of the complementary size passes. -/
def finalOK (e t k lo f size : ℕ) (V : List ℕ) (st : State) : Bool :=
  !(Nat.ble k (2 * size) && Nat.blt size k) || pairsOK e t lo f V st.doubled (k - size - 1) 1 1

/-- Search the supports by increasing labels from `next`, pruning at fourfold target hits. -/
def search (e t k lo f : ℕ) : ℕ → ℕ → ℕ → List ℕ → State → Bool
  | 0, _, size, V, st => finalOK e t k lo f size V st
  | fuel + 1, next, size, V, st => finalOK e t k lo f size V st &&
    (!Nat.blt (size + 1) k || (List.range' next (Nat.sub e next)).all fun r =>
      let st' := addLabel e t r st
      !keep e st' || search e t k lo f fuel (r + 1) (size + 1) (r :: V) st')

/-- The root branches of the search whose first positive label lies in `[first, first + len)`. -/
def rootSlice (e t k lo f first len : ℕ) : Bool :=
  (List.range' first len).all fun r =>
    let st' := addLabel e t r (initialState e t)
    !keep e st' || search e t k lo f (e - 2) (r + 1) 2 [r, 0] st'

/-- The root search passes once every first positive label lies in a passing slice. -/
theorem search_of_rootSlices {e t k lo f : ℕ} (he : 2 ≤ e) (hk : 3 ≤ k)
    (h : ∀ r, 1 ≤ r → r < e → ∃ first len, rootSlice e t k lo f first len = true ∧
      first ≤ r ∧ r < first + len) :
    search e t k lo f (e - 1) 1 1 [0] (initialState e t) = true := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 := ⟨e - 2, by omega⟩
  have hfinal : finalOK (d + 2) t k lo f 1 [0] (initialState (d + 2) t) = true := by
    have : Nat.ble k (2 * 1) = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]
      omega
    simp [finalOK, this]
  rw [show d + 2 - 1 = d + 1 by omega, search, hfinal, Bool.true_and, Bool.or_eq_true]
  right
  rw [List.all_eq_true]
  intro r hr
  have hr' := List.mem_range'_1.mp hr
  have hre : r < d + 2 := by
    have := hr'.2
    change r < 1 + (d + 2 - 1) at this
    omega
  obtain ⟨first, len, hslice, hfirst, hlen⟩ := h r hr'.1 hre
  rw [rootSlice, List.all_eq_true] at hslice
  exact hslice r (List.mem_range'_1.mpr ⟨hfirst, hlen⟩)

variable {e : ℕ} [NeZero e]

private theorem mirrorAt_lt (t r : ℕ) : mirrorAt e t r < e := Nat.mod_lt _ (NeZero.pos e)

private theorem cast_mirrorAt (t r : ℕ) : (mirrorAt e t r : ZMod e) = t - r := by
  have h : r % e ≤ e + t := by have := Nat.mod_lt r (NeZero.pos e); omega
  change (((e + t - r % e) % e : ℕ) : ZMod e) = _
  rw [ZMod.natCast_mod, Nat.cast_sub h, Nat.cast_add, ZMod.natCast_self, zero_add,
    ZMod.natCast_mod]

omit [NeZero e] in
private theorem val_cast_of_lt {r : ℕ} (hr : r < e) : (r : ZMod e).val = r := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr]

/-- The relation between a search state and its support. -/
structure Represents (e t : ℕ) [NeZero e] (st : State) (C : Finset (ZMod e)) : Prop where
  support : maskSet e st.support = C
  reflected : maskSet e st.reflected = C.image ((t : ZMod e) - ·)
  doubled : maskSet e st.doubled = C + C
  reflectedDouble : maskSet e st.reflectedDouble = (C + C).image ((t : ZMod e) - ·)

theorem initial_represents (t : ℕ) : Represents e t (initialState e t) {0} := by
  have hzero : maskSet e 1 = ({0} : Finset (ZMod e)) := by
    simpa using maskSet_oneBit (e := e) (NeZero.pos e)
  have hmir : maskSet e (2 ^ mirrorAt e t 0) = {(t : ZMod e)} := by
    rw [maskSet_oneBit (mirrorAt_lt t 0), cast_mirrorAt, Nat.cast_zero, sub_zero]
  exact ⟨hzero, by simpa [initialState] using hmir, by simpa [initialState] using hzero,
    by simpa [initialState] using hmir⟩

theorem addLabel_represents {t r : ℕ} {st : State} {C : Finset (ZMod e)}
    (h : Represents e t st C) (hr : r < e) :
    Represents e t (addLabel e t r st) (insert (r : ZMod e) C) := by
  have he := NeZero.pos e
  have hneg : ((e - r : ℕ) : ZMod e) = -(r : ZMod e) := by
    rw [Nat.cast_sub hr.le, ZMod.natCast_self, zero_sub]
  have hrr : ((2 * r % e : ℕ) : ZMod e) = (r : ZMod e) + r := by
    rw [ZMod.natCast_mod, two_mul, Nat.cast_add]
  have htr (D : Finset (ZMod e)) : (D.image ((r : ZMod e) + ·)).image ((t : ZMod e) - ·) =
      (D.image ((t : ZMod e) - ·)).image (-(r : ZMod e) + ·) := by
    simp only [Finset.image_image]
    congr 1
    funext q
    dsimp only [Function.comp_apply]
    abel
  constructor
  · change maskSet e (st.support ||| 2 ^ r) = _
    rw [maskSet_or, h.support, maskSet_oneBit hr, Finset.union_singleton]
  · change maskSet e (st.reflected ||| 2 ^ mirrorAt e t r) = _
    rw [maskSet_or, h.reflected, maskSet_oneBit (mirrorAt_lt t r), cast_mirrorAt,
      Finset.union_singleton, Finset.image_insert]
  · rw [insert_double]
    change maskSet e ((st.doubled ||| rotate e r st.support) ||| 2 ^ (2 * r % e)) = _
    rw [maskSet_or, maskSet_or, h.doubled, maskSet_rotate hr.le, h.support,
      maskSet_oneBit (Nat.mod_lt (2 * r) he), hrr]
  · rw [insert_double, Finset.image_union, Finset.image_union, htr]
    change maskSet e ((st.reflectedDouble ||| rotate e (e - r) st.reflected) |||
      2 ^ mirrorAt e t (2 * r)) = _
    rw [maskSet_or, maskSet_or, h.reflectedDouble, maskSet_rotate (Nat.sub_le _ _), h.reflected,
      hneg, maskSet_oneBit (mirrorAt_lt t (2 * r)), cast_mirrorAt, two_mul, Nat.cast_add,
      Finset.image_singleton]

theorem keep_of_no_hit {t : ℕ} {st : State} {C : Finset (ZMod e)} (h : Represents e t st C)
    (hmiss : (t : ZMod e) ∉ (C + C) + (C + C)) : keep e st = true := by
  rw [keep, Nat.beq_eq]
  change (st.doubled &&& st.reflectedDouble) % 2 ^ e = 0
  apply Nat.zero_of_testBit_eq_false
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_land]
  by_cases hlt : j < e
  · simp only [hlt, decide_true, Bool.true_and]
    by_contra! hc
    have hj : st.doubled.testBit j = true ∧ st.reflectedDouble.testBit j = true := by
      simpa only [Bool.and_eq_true] using (Bool.eq_true_of_not_eq_false hc)
    have hz := val_cast_of_lt (e := e) hlt
    have hmem : (j : ZMod e) ∈ maskSet e st.doubled := mem_maskSet.mpr (by rw [hz]; exact hj.1)
    rw [h.doubled] at hmem
    have hmir : (j : ZMod e) ∈ maskSet e st.reflectedDouble :=
      mem_maskSet.mpr (by rw [hz]; exact hj.2)
    rw [h.reflectedDouble] at hmir
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hmir
    exact hmiss (Finset.mem_add.mpr ⟨_, hmem, q, hq, by rw [← heq, sub_add_cancel]⟩)
  · simp [hlt]

private theorem maskSet_eq_labelSet (x : ℕ) :
    maskSet e x = labelSet e ((List.range e).filter x.testBit) := by
  ext z
  rw [mem_maskSet, mem_labelSet]
  constructor
  · intro h
    exact ⟨z.val, List.mem_filter.mpr ⟨List.mem_range.mpr (ZMod.val_lt z), h⟩,
      ZMod.natCast_zmod_val z⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hi, hb⟩ := List.mem_filter.mp hi
    rwa [val_cast_of_lt (List.mem_range.mp hi)]

private theorem maskSet_fold (a b : ℕ) :
    ∀ xs : List ℕ, (∀ i ∈ xs, i < e) →
      maskSet e (xs.foldr (fun i acc => cond (a.testBit i) (Nat.lor (rotate e i b) acc) acc) 0)
        = labelSet e (xs.filter a.testBit) + maskSet e b
  | [], _ => by
    ext z
    simp [mem_maskSet, labelSet]
  | i :: xs, hxs => by
    have ih := maskSet_fold a b xs fun j hj => hxs j (List.mem_cons_of_mem _ hj)
    have hi := hxs i List.mem_cons_self
    rw [List.foldr_cons, List.filter_cons]
    cases h : a.testBit i
    · simpa using ih
    · simp only [Bool.cond_true, ite_true]
      change maskSet e (rotate e i b ||| _) = _
      rw [maskSet_or, maskSet_rotate hi.le, ih]
      ext z
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_add, mem_labelSet,
        List.mem_cons]
      constructor
      · rintro (⟨q, hq, rfl⟩ | ⟨y, ⟨j, hj, rfl⟩, q, hq, rfl⟩)
        · exact ⟨i, ⟨i, Or.inl rfl, rfl⟩, q, hq, rfl⟩
        · exact ⟨j, ⟨j, Or.inr hj, rfl⟩, q, hq, rfl⟩
      · rintro ⟨y, ⟨j, rfl | hj, rfl⟩, q, hq, rfl⟩
        · exact Or.inl ⟨q, hq, rfl⟩
        · exact Or.inr ⟨j, ⟨j, hj, rfl⟩, q, hq, rfl⟩

theorem maskSet_maskSum (a b : ℕ) : maskSet e (maskSum e a b) = maskSet e a + maskSet e b := by
  rw [maskSum, maskSet_fold a b _ fun i hi => List.mem_range.mp hi, maskSet_eq_labelSet a]

theorem hitMask_sound {t x : ℕ} (h : hitMask e t x = true) :
    (t : ZMod e) ∈ maskSet e x + maskSet e x := by
  obtain ⟨i, hi, hb⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true] at hb
  have hi := List.mem_range.mp hi
  refine Finset.mem_add.mpr ⟨i, mem_maskSet.mpr ?_, mirrorAt e t i, mem_maskSet.mpr ?_, ?_⟩
  · rw [val_cast_of_lt hi]
    exact hb.1
  · rw [val_cast_of_lt (mirrorAt_lt t i)]
    exact hb.2
  · rw [cast_mirrorAt]
    abel

theorem card_maskSet (x : ℕ) : (maskSet e x).card = countMask e x := by
  rw [maskSet_eq_labelSet, labelSet, List.toFinset_card_of_nodup, List.length_map, countMask]
  refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
  intro i hi j hj hij
  have hi' := List.mem_range.mp (List.mem_filter.mp hi).1
  have hj' := List.mem_range.mp (List.mem_filter.mp hj).1
  simpa [val_cast_of_lt hi', val_cast_of_lt hj'] using congrArg ZMod.val hij

/-- The conclusion for one pair: the target is hit, or the half-word sum has the wrong size. -/
def PairHit (e t lo f : ℕ) (U V : Finset (ZMod e)) : Prop :=
  (t : ZMod e) ∈ ((U + U) + (V + V)) + ((U + U) + (V + V)) ∨
    ¬(lo ≤ ((U + U) + (V + V)).card ∧ 2 * ((U + U) + (V + V)).card + f ≤ e)

omit [NeZero e] in
private theorem exists_min_val {D : Finset (ZMod e)} (hD : D.Nonempty) :
    ∃ x ∈ D, ∀ y ∈ D, x.val ≤ y.val := by
  obtain ⟨x, hx, hmin⟩ := D.exists_min_image ZMod.val hD
  exact ⟨x, hx, hmin⟩

omit [NeZero e] in
private theorem labelSet_cons (c : ℕ) (l : List ℕ) :
    labelSet e (c :: l) = insert (c : ZMod e) (labelSet e l) := by
  simp [labelSet]

theorem pairsOK_sound {t lo f d : ℕ} {Vl : List ℕ} {V : Finset (ZMod e)}
    (hd : maskSet e d = V + V) (hV : labelSet e Vl = V) (hVl : ∀ c ∈ Vl, c < e) :
    ∀ {r u next : ℕ} {U : Finset (ZMod e)}, pairsOK e t lo f Vl d r u next = true →
      maskSet e u ⊆ U → U ⊆ V → (∀ x ∈ U \ maskSet e u, next ≤ x.val) →
      (U \ maskSet e u).card = r → PairHit e t lo f U V
  | 0, u, _, U, h, hu, _, _, hr => by
    have hU : maskSet e u = U :=
      le_antisymm hu (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hr))
    have hX : maskSet e (maskSum e (maskSum e u u) d) = (U + U) + (V + V) := by
      rw [maskSet_maskSum, maskSet_maskSum, hU, hd]
    simp only [pairsOK, pairOK, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      Bool.and_eq_true, Nat.ble_eq] at h
    rcases h with h | h
    · exact Or.inl (hX ▸ hitMask_sound h)
    · refine Or.inr fun hc => h ?_
      rwa [← hX, card_maskSet] at hc
  | r + 1, u, next, U, h, hu, hUV, hnext, hr => by
    obtain ⟨x, hx, hmin⟩ := exists_min_val (Finset.card_pos.mp (by omega : 0 < (U \ maskSet e u).card))
    have hx' := Finset.mem_sdiff.mp hx
    obtain ⟨c, hc, rfl⟩ := mem_labelSet.mp (hV ▸ hUV hx'.1)
    have hce := hVl c hc
    have hcv := val_cast_of_lt hce
    simp only [pairsOK, List.all_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
    rcases h c hc with hlt | hnext'
    · have := hnext _ hx
      omega
    have hins : maskSet e (Nat.lor u (2 ^ c)) = insert (c : ZMod e) (maskSet e u) := by
      change maskSet e (u ||| 2 ^ c) = _
      rw [maskSet_or, maskSet_oneBit hce, Finset.union_singleton]
    refine pairsOK_sound hd hV hVl hnext' (hins ▸ Finset.insert_subset hx'.1 hu) hUV ?_ ?_
    · intro y hy
      rw [hins, Finset.sdiff_insert, Finset.mem_erase] at hy
      have hle := hmin y hy.2
      have hne : y.val ≠ (c : ZMod e).val := fun h => hy.1 (ZMod.val_injective e h)
      omega
    · rw [hins, Finset.sdiff_insert, Finset.card_erase_of_mem hx, hr, Nat.add_sub_cancel]

theorem finalOK_sound {t k lo f size : ℕ} {Vl : List ℕ} {st : State} {V U : Finset (ZMod e)}
    (h : finalOK e t k lo f size Vl st = true) (hst : Represents e t st V) (hsize : V.card = size)
    (hV : labelSet e Vl = V) (hVl : ∀ c ∈ Vl, c < e) (hU0 : 0 ∈ U) (hUV : U ⊆ V)
    (hk : U.card + V.card = k) : PairHit e t lo f U V := by
  have hle := Finset.card_le_card hUV
  have hpos := Finset.card_pos.mpr ⟨0, hU0⟩
  simp only [finalOK, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  rcases h with h | h
  · exact absurd ⟨by omega, by omega⟩ h
  have hone : maskSet e 1 = ({0} : Finset (ZMod e)) := by
    simpa using maskSet_oneBit (e := e) (NeZero.pos e)
  refine pairsOK_sound hst.doubled hV hVl h (hone ▸ Finset.singleton_subset_iff.mpr hU0) hUV ?_ ?_
  · intro x hx
    rw [hone, Finset.mem_sdiff, Finset.mem_singleton] at hx
    exact Nat.one_le_iff_ne_zero.mpr fun h0 => hx.2 ((ZMod.val_eq_zero x).mp h0)
  · rw [hone, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hU0]
    omega

theorem search_sound {t k lo f : ℕ} :
    ∀ {fuel next size : ℕ} {Vl : List ℕ} {st : State} {C : Finset (ZMod e)},
      search e t k lo f fuel next size Vl st = true → Represents e t st C → C.card = size →
      labelSet e Vl = C → (∀ c ∈ Vl, c < e) → 0 ∈ C →
      ∀ V : Finset (ZMod e), C ⊆ V → (∀ x ∈ V \ C, next ≤ x.val) → (V \ C).card ≤ fuel →
        V.card < k → (t : ZMod e) ∉ (V + V) + (V + V) →
        ∀ U : Finset (ZMod e), 0 ∈ U → U ⊆ V → U.card + V.card = k → PairHit e t lo f U V := by
  intro fuel
  induction fuel with
  | zero =>
    intro next size Vl st C h hst hsize hVl hlt h0 V hCV _ hfuel _ _ U hU0 hUV hk
    have hCeq : C = V :=
      le_antisymm hCV (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega)))
    subst hCeq
    exact finalOK_sound h hst hsize hVl hlt hU0 hUV hk
  | succ fuel ih =>
    intro next size Vl st C h hst hsize hVl hlt h0 V hCV hnext hfuel hk hmiss U hU0 hUV hkU
    simp only [search, Bool.and_eq_true] at h
    by_cases hVC : V \ C = ∅
    · have hCeq : C = V := le_antisymm hCV (Finset.sdiff_eq_empty_iff_subset.mp hVC)
      subst hCeq
      exact finalOK_sound h.1 hst hsize hVl hlt hU0 hUV hkU
    obtain ⟨x, hx, hmin⟩ := exists_min_val (Finset.nonempty_iff_ne_empty.mpr hVC)
    have hx' := Finset.mem_sdiff.mp hx
    have hxe := ZMod.val_lt x
    have hlarger : C.card < V.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hCV, fun h => hx'.2 (h ▸ hx'.1)⟩)
    have hst' := addLabel_represents (t := t) hst hxe
    rw [ZMod.natCast_zmod_val] at hst'
    have hsub : insert x C ⊆ V := Finset.insert_subset hx'.1 hCV
    have hadd := Finset.add_subset_add hsub hsub
    have hkeep := keep_of_no_hit hst' fun h => hmiss (Finset.add_subset_add hadd hadd h)
    have h2 := h.2
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.blt_eq,
      List.all_eq_true, List.mem_range'_1] at h2
    rcases h2 with h2 | h2
    · omega
    rcases h2 x.val ⟨hnext x hx, by change x.val < next + (e - next); omega⟩ with h3 | h3
    · rw [hkeep] at h3
      exact absurd h3 (by decide)
    refine ih h3 hst' (by rw [Finset.card_insert_of_notMem hx'.2, hsize]) ?_ ?_
      (Finset.mem_insert_of_mem h0) V hsub ?_ ?_ hk hmiss U hU0 hUV hkU
    · rw [labelSet_cons, hVl, ZMod.natCast_zmod_val]
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hxe
      · exact hlt c hc
    · intro y hy
      rw [Finset.sdiff_insert, Finset.mem_erase] at hy
      have hle := hmin y hy.2
      have hne : y.val ≠ x.val := fun h => hy.1 (ZMod.val_injective e h)
      omega
    · rw [Finset.sdiff_insert, Finset.card_erase_of_mem hx]
      omega

/-- **Literal exclusion by search.** If the search from `{0}` passes, every pair `0 ∈ U ⊆ V`
with `|U| + |V| = k` whose half-word sum `X` has `lo ≤ |X|` and `2 |X| + f ≤ e` has the target
in `X + X`. -/
theorem hits_of_search {t k lo f : ℕ}
    (hs : search e t k lo f (e - 1) 1 1 [0] (initialState e t) = true)
    {U V : Finset (ZMod e)} (h0 : 0 ∈ U) (hUV : U ⊆ V) (hk : U.card + V.card = k)
    (hlo : lo ≤ ((U + U) + (V + V)).card) (hup : 2 * ((U + U) + (V + V)).card + f ≤ e) :
    (t : ZMod e) ∈ ((U + U) + (V + V)) + ((U + U) + (V + V)) := by
  by_contra hmiss
  have hVX : V + V ⊆ (U + U) + (V + V) := fun x hx =>
    Finset.mem_add.mpr ⟨0, Finset.mem_add.mpr ⟨0, h0, 0, h0, zero_add 0⟩, x, hx, zero_add x⟩
  have hpos := Finset.card_pos.mpr ⟨0, h0⟩
  have hV0 := hUV h0
  have hcard : V.card ≤ e := (Finset.card_le_univ V).trans_eq (ZMod.card e)
  have hfin := search_sound hs (initial_represents t) (by simp) (by simp [labelSet])
    (by simpa using NeZero.pos e)
    (Finset.mem_singleton_self 0) V (Finset.singleton_subset_iff.mpr hV0) ?_ ?_ (by omega)
    (fun h => hmiss (Finset.add_subset_add hVX hVX h)) U h0 hUV hk
  · exact hfin.elim hmiss fun h => h ⟨hlo, hup⟩
  · intro x hx
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
    exact Nat.one_le_iff_ne_zero.mpr fun h0 => hx.2 ((ZMod.val_eq_zero x).mp h0)
  · rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hV0]
    omega

end Erdos361.Certificates.T4Exclusion
