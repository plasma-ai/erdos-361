module

public import Erdos361.Certificates.T4Receivers.PairCensus
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! # Soundness of the pruned mixed-sum support search -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.T4Receivers

/-- Interpret the low `e` bits of a mask as a set of cyclic labels. -/
def maskSet (e mask : ℕ) [NeZero e] : Finset (ZMod e) :=
  Finset.univ.filter (fun r => mask.testBit r.val)

/-- The membership predicate for the mask interpretation. -/
theorem mem_maskSet {e mask : ℕ} [NeZero e] {r : ZMod e} :
    r ∈ maskSet e mask ↔ mask.testBit r.val = true := by
  simp [maskSet]

/-- The mask of a bitwise or is the union of the masks. -/
theorem maskSet_or {e b c : ℕ} [NeZero e] :
    maskSet e (b ||| c) = maskSet e b ∪ maskSet e c := by
  ext r
  simp only [Finset.mem_union, mem_maskSet, Nat.testBit_lor, Bool.or_eq_true]

/-- The mask of a single bit below `e` is that label alone. -/
theorem maskSet_oneBit {e r : ℕ} [NeZero e] (hr : r < e) :
    maskSet e (2 ^ r) = {(r : ZMod e)} := by
  ext z
  rw [mem_maskSet, Nat.testBit_two_pow, decide_eq_true_eq, Finset.mem_singleton]
  constructor
  · intro h
    rw [h, ZMod.natCast_zmod_val]
  · rintro rfl
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr]

/-- The bits of a rotation by `r ≤ e` are the input bits shifted by `r` modulo `e`. -/
theorem testBit_rotate {e r bits j : ℕ} (hr : r ≤ e) (hj : j < e) :
    (rotate e r bits).testBit j = true ↔
      ∃ i < e, bits.testBit i = true ∧ (i + r) % e = j := by
  change (((bits <<< r) % 2 ^ e) ||| ((bits % 2 ^ e) >>> (e - r))).testBit j = true ↔ _
  simp only [Nat.testBit_lor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (⟨_, h, hb⟩ | ⟨hi, hb⟩)
    · exact ⟨j - r, by omega, hb, by rw [show j - r + r = j by omega, Nat.mod_eq_of_lt hj]⟩
    · refine ⟨e - r + j, hi, hb, ?_⟩
      rw [show e - r + j + r = j + e by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · rintro ⟨i, hi, hb, he⟩
    by_cases h : i + r < e
    · rw [Nat.mod_eq_of_lt h] at he
      exact Or.inl ⟨hj, by omega, by rwa [show j - r = i by omega]⟩
    · have he' : i + r = (i + r - e) + e := by omega
      rw [he', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i + r - e < e)] at he
      exact Or.inr ⟨by omega, by rwa [show e - r + j = i by omega]⟩

/-- The mask of a rotation by `r ≤ e` is the translate of the mask by `r`. -/
theorem maskSet_rotate {e r bits : ℕ} [NeZero e] (hr : r ≤ e) :
    maskSet e (rotate e r bits) = (maskSet e bits).image ((r : ZMod e) + ·) := by
  ext z
  rw [mem_maskSet, testBit_rotate hr (ZMod.val_lt z), Finset.mem_image]
  constructor
  · rintro ⟨i, hi, hbit, hsum⟩
    refine ⟨(i : ZMod e), mem_maskSet.mpr ?_, ?_⟩
    · rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hi]
    · rw [add_comm, ← Nat.cast_add, ← ZMod.natCast_mod, hsum, ZMod.natCast_zmod_val]
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q.val, ZMod.val_lt _, mem_maskSet.mp hq, ?_⟩
    rw [add_comm, ZMod.val_add, ZMod.val_natCast, Nat.mod_add_mod]

/-- The reflection of a support in the normalized target `3`. -/
def reflectSupport {e : ℕ} (C : Finset (ZMod e)) : Finset (ZMod e) :=
  C.image ((3 : ZMod e) - ·)

private theorem cast_mirror {e r : ℕ} [NeZero e] :
    (mirror e r : ZMod e) = 3 - (r : ZMod e) := by
  have h : r % e ≤ e + 3 := by have := Nat.mod_lt r (NeZero.pos e); omega
  change (((e + 3 - r % e) % e : ℕ) : ZMod e) = _
  rw [ZMod.natCast_mod, Nat.cast_sub h, Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_mod]
  norm_num

private theorem reflectSupport_union {e : ℕ} (C D : Finset (ZMod e)) :
    reflectSupport (C ∪ D) = reflectSupport C ∪ reflectSupport D :=
  Finset.image_union _ _

private theorem reflectSupport_translate {e : ℕ} (C : Finset (ZMod e)) (r : ZMod e) :
    reflectSupport (C.image (r + ·)) = (reflectSupport C).image (-r + ·) := by
  simp only [reflectSupport, Finset.image_image]
  congr 1
  funext q
  dsimp only [Function.comp_apply]
  abel

/-- The doubled set of an insertion adds the translate by the new label and its double. -/
theorem insert_double {e : ℕ} (C : Finset (ZMod e)) (r : ZMod e) :
    insert r C + insert r C = ((C + C) ∪ C.image (r + ·)) ∪ {r + r} := by
  ext z
  simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_singleton]
  constructor
  · rintro ⟨u, rfl | hu, v, rfl | hv, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl (Or.inr ⟨v, hv, rfl⟩)
    · exact Or.inl (Or.inr ⟨u, hu, by ac_rfl⟩)
    · exact Or.inl (Or.inl ⟨u, hu, v, hv, rfl⟩)
  · rintro ((⟨u, hu, v, hv, huv⟩ | ⟨v, hv, hr⟩) | rfl)
    · exact ⟨u, Or.inr hu, v, Or.inr hv, huv⟩
    · exact ⟨r, Or.inl rfl, v, Or.inr hv, hr⟩
    · exact ⟨r, Or.inl rfl, r, Or.inl rfl, rfl⟩

/-- The relation between a search state and its pointwise sumsets. -/
structure Represents {e : ℕ} [NeZero e] (state : SumState) (C : Finset (ZMod e)) : Prop where
  support : maskSet e state.support = C
  reflected : maskSet e state.reflected = reflectSupport C
  doubled : maskSet e state.doubled = C + C
  reflectedDouble : maskSet e state.reflectedDouble = reflectSupport (C + C)

/-- The root represents the required zero label. -/
theorem initial_represents {e : ℕ} [NeZero e] (he : 3 < e) :
    Represents initial ({0} : Finset (ZMod e)) := by
  have hzero : maskSet e 1 = ({0} : Finset (ZMod e)) := by
    simpa using (maskSet_oneBit (by omega : 0 < e))
  have hthree : maskSet e 8 = ({3} : Finset (ZMod e)) := maskSet_oneBit he
  exact ⟨hzero, by simpa [initial, reflectSupport] using hthree,
    by simpa [initial] using hzero, by simpa [initial, reflectSupport] using hthree⟩

/-- The incremental bit arithmetic preserves the mask interpretation. -/
theorem addLabel_represents {e r : ℕ} [NeZero e] {state : SumState} {C : Finset (ZMod e)}
    (h : Represents state C) (hr : r < e) :
    Represents (addLabel e r state) (insert (r : ZMod e) C) := by
  have he := NeZero.pos e
  have hm (j : ℕ) : mirror e j < e := Nat.mod_lt _ he
  have hneg : ((e - r : ℕ) : ZMod e) = -(r : ZMod e) := by
    rw [Nat.cast_sub hr.le, ZMod.natCast_self, zero_sub]
  have hrr : ((2 * r % e : ℕ) : ZMod e) = (r : ZMod e) + r := by
    rw [ZMod.natCast_mod, two_mul, Nat.cast_add]
  constructor
  · change maskSet e (state.support ||| 2 ^ r) = _
    rw [maskSet_or, h.support, maskSet_oneBit hr, Finset.union_singleton]
  · change maskSet e (state.reflected ||| 2 ^ mirror e r) = _
    rw [maskSet_or, h.reflected, maskSet_oneBit (hm r), cast_mirror, Finset.union_singleton]
    simp only [reflectSupport, Finset.image_insert]
  · rw [insert_double]
    change maskSet e ((state.doubled ||| rotate e r state.support) ||| 2 ^ (2 * r % e)) = _
    rw [maskSet_or, maskSet_or, h.doubled, maskSet_rotate hr.le, h.support,
      maskSet_oneBit (Nat.mod_lt (2 * r) he), hrr]
  · rw [insert_double, reflectSupport_union, reflectSupport_union, reflectSupport_translate]
    change maskSet e ((state.reflectedDouble ||| rotate e (e - r) state.reflected) |||
      2 ^ mirror e (2 * r)) = _
    rw [maskSet_or, maskSet_or, h.reflectedDouble, maskSet_rotate (Nat.sub_le _ _), h.reflected,
      hneg, maskSet_oneBit (hm (2 * r)), cast_mirror, two_mul, Nat.cast_add]
    simp only [reflectSupport, Finset.image_singleton]

/-- Only a support with a fourfold target hit is pruned. -/
theorem keep_of_no_hit {e : ℕ} [NeZero e] {state : SumState} {C : Finset (ZMod e)}
    (h : Represents state C) (hmiss : (3 : ZMod e) ∉ (C + C) + (C + C)) :
    keep e state = true := by
  rw [keep, Nat.beq_eq]
  change (state.doubled &&& state.reflectedDouble) % 2 ^ e = 0
  apply Nat.zero_of_testBit_eq_false
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_land]
  by_cases hlt : j < e
  · simp only [hlt, decide_true, Bool.true_and]
    by_contra! hc
    have hj : state.doubled.testBit j = true ∧ state.reflectedDouble.testBit j = true := by
      simpa only [Bool.and_eq_true] using (Bool.eq_true_of_not_eq_false hc)
    have hz : ((j : ZMod e).val) = j := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have hmem : (j : ZMod e) ∈ maskSet e state.doubled := mem_maskSet.mpr (by rw [hz]; exact hj.1)
    rw [h.doubled] at hmem
    have hmir : (j : ZMod e) ∈ maskSet e state.reflectedDouble :=
      mem_maskSet.mpr (by rw [hz]; exact hj.2)
    rw [h.reflectedDouble] at hmir
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hmir
    exact hmiss (Finset.mem_add.mpr ⟨_, hmem, q, hq, by rw [← heq, sub_add_cancel]⟩)
  · simp [hlt]

private theorem length_bound (e : ℕ) (xs : List ℕ) (start : ℕ) (hs : start ≤ e)
    (horder : xs.Pairwise (· < ·)) (hmem : ∀ r ∈ xs, start ≤ r ∧ r < e) :
    xs.length ≤ e - start := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxe⟩ := hmem x (by simp)
    rw [List.pairwise_cons] at horder
    have h := ih (x + 1) (by omega) horder.2 fun r hr =>
      ⟨horder.1 _ hr, (hmem r (by simp [hr])).2⟩
    simp only [List.length_cons]
    omega

/-- Every admissible completion by an increasing list is included in the search. -/
theorem searchSumSupports_complete {e : ℕ} [NeZero e] {C X : Finset (ZMod e)}
    {state : SumState} (xs : List ℕ) (next : ℕ) (hX : Represents state X)
    (horder : xs.Pairwise (· < ·)) (hmem : ∀ r ∈ xs, next ≤ r ∧ r < e)
    (hcover : C = X ∪ xs.toFinset.image (Nat.cast : ℕ → ZMod e))
    (hmiss : (3 : ZMod e) ∉ (C + C) + (C + C)) :
    ∃ mask ∈ searchSumSupports e xs.length next state, maskSet e mask = C := by
  classical
  induction xs generalizing next state X with
  | nil => exact ⟨state.support, by simp [searchSumSupports], by simpa [hcover] using hX.support⟩
  | cons r xs ih =>
    rw [List.pairwise_cons] at horder
    obtain ⟨hr, hre⟩ := hmem r (by simp)
    have hrest (x : ℕ) (hx : x ∈ xs) : r + 1 ≤ x ∧ x < e :=
      ⟨horder.1 _ hx, (hmem x (by simp [hx])).2⟩
    have hlen := length_bound e xs (r + 1) (by omega) horder.2 hrest
    have hcover' : C = insert (r : ZMod e) X ∪ xs.toFinset.image (Nat.cast : ℕ → ZMod e) := by
      rw [hcover, List.toFinset_cons, Finset.image_insert, Finset.union_insert,
        Finset.insert_union]
    have hX' := addLabel_represents hX hre
    have hsub : insert (r : ZMod e) X ⊆ C := hcover' ▸ Finset.subset_union_left
    have hadd := Finset.add_subset_add hsub hsub
    have hkeep := keep_of_no_hit hX' fun h => hmiss (Finset.add_subset_add hadd hadd h)
    obtain ⟨mask, hm, hmask⟩ := ih (r + 1) hX' horder.2 hrest hcover'
    refine ⟨mask, ?_, hmask⟩
    simp only [List.length_cons, searchSumSupports, List.mem_flatMap]
    refine ⟨r, List.mem_range'_1.mpr ⟨hr, ?_⟩, ?_⟩
    · change r < next + (e + 1 - (next + (xs.length + 1)))
      omega
    simpa only [ite_eq_left hkeep] using hm

private theorem labelList_image {e : ℕ} [NeZero e] {xs : List ℕ} {C : Finset (ZMod e)}
    (hxs : ∀ r, r ∈ xs ↔ r < e ∧ (r : ZMod e) ∈ C) :
    xs.toFinset.image (Nat.cast : ℕ → ZMod e) = C := by
  ext r
  constructor
  · intro hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    exact ((hxs i).mp (List.mem_toFinset.mp hi)).2
  · intro hr
    refine Finset.mem_image.mpr ⟨r.val, List.mem_toFinset.mpr ((hxs _).mpr ⟨ZMod.val_lt r, ?_⟩),
      ZMod.natCast_zmod_val r⟩
    simpa only [ZMod.natCast_zmod_val] using hr

private theorem labelList_length {e : ℕ} [NeZero e] {xs : List ℕ} {C : Finset (ZMod e)}
    (hxs : ∀ r, r ∈ xs ↔ r < e ∧ (r : ZMod e) ∈ C) (hn : xs.Nodup) :
    xs.length = C.card := by
  rw [← labelList_image hxs, Finset.card_image_of_injOn, List.toFinset_card_of_nodup hn]
  intro r hr q hq heq
  have hr' := ((hxs r).mp (List.mem_toFinset.mp (Finset.mem_coe.mp hr))).1
  have hq' := ((hxs q).mp (List.mem_toFinset.mp (Finset.mem_coe.mp hq))).1
  have h := congrArg ZMod.val heq
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hr', Nat.mod_eq_of_lt hq'] using h

/-- A zero-containing support omitting the fourfold target occurs in the root enumeration. -/
theorem rootSearch_complete {e : ℕ} [NeZero e] (he : 3 < e) {C : Finset (ZMod e)}
    (hzero : 0 ∈ C) (hmiss : (3 : ZMod e) ∉ (C + C) + (C + C)) :
    ∃ mask ∈ searchSumSupports e (C.card - 1) 1 initial, maskSet e mask = C := by
  let xs := (List.range e).filter fun r : ℕ => decide ((r : ZMod e) ∈ C.erase 0)
  have hxs (r : ℕ) : r ∈ xs ↔ r < e ∧ (r : ZMod e) ∈ C.erase 0 := by simp [xs]
  have hlen := labelList_length hxs ((List.nodup_range (n := e)).filter _)
  rw [Finset.card_erase_of_mem hzero] at hlen
  have horder : xs.Pairwise (· < ·) := List.pairwise_lt_range.sublist List.filter_sublist
  have hmem (r : ℕ) (hr : r ∈ xs) : 1 ≤ r ∧ r < e := by
    obtain ⟨hre, hrC⟩ := (hxs r).mp hr
    refine ⟨Nat.pos_of_ne_zero ?_, hre⟩
    rintro rfl
    exact (Finset.mem_erase.mp hrC).1 (by simp)
  have hcover : C = {0} ∪ xs.toFinset.image (Nat.cast : ℕ → ZMod e) := by
    rw [labelList_image hxs, Finset.singleton_union, Finset.insert_erase hzero]
  simpa only [hlen] using
    searchSumSupports_complete xs 1 (initial_represents he) horder hmem hcover hmiss

private theorem mem_maskLabels {e c r : ℕ} [NeZero e] :
    r ∈ maskLabels e c ↔ r < e ∧ (r : ZMod e) ∈ maskSet e c := by
  simp only [maskLabels, List.mem_filter, List.mem_range, mem_maskSet, ZMod.val_natCast]
  exact and_congr_right fun h => by rw [Nat.mod_eq_of_lt h]

private theorem testBit_listMask (xs : List ℕ) (r : ℕ) :
    (listMask xs).testBit r = true ↔ r ∈ xs := by
  induction xs with
  | nil => simp [listMask]
  | cons x xs ih =>
    change ((2 ^ x) ||| listMask xs).testBit r = true ↔ _
    rw [Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private theorem maskSet_listMask {e : ℕ} [NeZero e] {xs : List ℕ} {C : Finset (ZMod e)}
    (hxs : ∀ r, r ∈ xs ↔ r < e ∧ (r : ZMod e) ∈ C) :
    maskSet e (listMask xs) = C := by
  ext r
  rw [mem_maskSet, testBit_listMask, hxs, ZMod.natCast_zmod_val]
  exact and_iff_right (ZMod.val_lt _)

private theorem sameLabels_of_maskSet_eq {e a b : ℕ} [NeZero e]
    (h : maskSet e a = maskSet e b) : sameLabels e a b = true := by
  rw [sameLabels, Nat.beq_eq]
  change a % 2 ^ e = b % 2 ^ e
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hr : r < e
  · have hz : ((r : ZMod e).val) = r := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr]
    have hm : (r : ZMod e) ∈ maskSet e a ↔ (r : ZMod e) ∈ maskSet e b := by rw [h]
    simp only [hr, decide_true, Bool.true_and]
    rw [Bool.eq_iff_iff]
    simpa only [mem_maskSet, hz] using hm
  · simp [hr]

private theorem maskSet_fold_sum {e : ℕ} [NeZero e] (xs : List ℕ) (b : ℕ)
    (hxs : ∀ r ∈ xs, r < e) :
    maskSet e (xs.foldr (fun r bits => Nat.lor (rotate e r b) bits) 0) =
      xs.toFinset.image (Nat.cast : ℕ → ZMod e) + maskSet e b := by
  induction xs with
  | nil => ext r; simp [mem_maskSet]
  | cons r xs ih =>
    change maskSet e (rotate e r b ||| xs.foldr (fun r bits => Nat.lor (rotate e r b) bits) 0) = _
    rw [maskSet_or, maskSet_rotate (hxs r (by simp)).le, ih (fun x hx => hxs x (by simp [hx])),
      List.toFinset_cons, Finset.image_insert]
    ext z
    simp only [Finset.mem_union, Finset.mem_add, Finset.mem_image, Finset.mem_insert]
    aesop

private theorem maskSet_sumMask {e a b : ℕ} [NeZero e] :
    maskSet e (sumMask e a b) = maskSet e a + maskSet e b := by
  rw [sumMask, maskSet_fold_sum _ _ (fun _ hr => (mem_maskLabels.mp hr).1),
    labelList_image (fun _ => mem_maskLabels)]

/-- A checked sum support lists every pair that realizes it with the required ranks. -/
theorem checkPairs_complete {e rank longRank c : ℕ} [NeZero e] {A B : Finset (ZMod e)}
    (pairs : List (ℕ × ℕ)) (hc : maskSet e c = A + B) (hzero : 0 ∈ B) (hBA : B ⊆ A)
    (hrank : A.card + B.card = rank) (hlong : A.card ≤ longRank)
    (hcheck : checkPairs e rank longRank c pairs = true) :
    ∃ ab ∈ pairs, maskSet e ab.1 = A ∧ maskSet e ab.2 = B := by
  let L := maskLabels e c
  let b := L.filter fun r : ℕ => decide ((r : ZMod e) ∈ B)
  let d := (L.filter (available e c b)).filter fun r : ℕ => decide ((r : ZMod e) ∈ A \ B)
  have hA (r : ZMod e) (hr : r ∈ A) : r ∈ maskSet e c := by
    rw [hc]
    simpa only [add_zero] using Finset.add_mem_add hr hzero
  have hb (r : ℕ) : r ∈ b ↔ r < e ∧ (r : ZMod e) ∈ B := by
    simp only [b, L, List.mem_filter, decide_eq_true_eq, mem_maskLabels]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hA _ (hBA h.2)⟩, h.2⟩⟩
  have hd (r : ℕ) : r ∈ d ↔ r < e ∧ (r : ZMod e) ∈ A \ B := by
    simp only [d, L, List.mem_filter, decide_eq_true_eq, mem_maskLabels]
    refine ⟨fun h => ⟨h.1.1.1, h.2⟩, fun h => ⟨⟨⟨h.1, hA _ (Finset.mem_sdiff.mp h.2).1⟩, ?_⟩,
      h.2⟩⟩
    have hn : r ∉ b := fun hm => (Finset.mem_sdiff.mp h.2).2 ((hb r).mp hm).2
    simp only [available, List.contains_eq_mem, hn, decide_false, Bool.not_false, Bool.true_and]
    apply List.all_eq_true.mpr
    intro q hq
    have hmem : (((r + q : ℕ) : ZMod e)) ∈ maskSet e c := by
      rw [hc, Nat.cast_add]
      exact Finset.add_mem_add (Finset.mem_sdiff.mp h.2).1 ((hb q).mp hq).2
    simpa only [mem_maskSet, ZMod.val_natCast] using hmem
  have hL : L.Nodup := (List.nodup_range (n := e)).filter _
  have hblen := labelList_length hb (hL.filter _)
  have hdlen := labelList_length hd ((hL.filter _).filter _)
  rw [Finset.card_sdiff_of_subset hBA] at hdlen
  have hbm : maskSet e (listMask b) = B := maskSet_listMask hb
  have ham : maskSet e (listMask (d ++ b)) = A := by
    apply maskSet_listMask
    intro r
    simp only [List.mem_append, hd, hb, Finset.mem_sdiff]
    constructor
    · exact fun h => h.elim (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, hBA h.2⟩)
    · rintro ⟨h, hr⟩
      by_cases hB : (r : ZMod e) ∈ B
      · exact Or.inr ⟨h, hB⟩
      · exact Or.inl ⟨h, hr, hB⟩
  let ab := (listMask (d ++ b), listMask b)
  have hfound : ab ∈ expandPairs e rank longRank c := by
    rw [expandPairs, List.mem_flatMap]
    refine ⟨b, List.mem_sublists.mpr List.filter_sublist, ?_⟩
    have hbz : b.contains 0 = true := List.contains_iff_mem.mpr
      ((hb 0).mpr ⟨NeZero.pos e, by simpa using hzero⟩)
    have hbRank : 2 * b.length ≤ rank := by have := Finset.card_le_card hBA; omega
    have hbLong : rank - b.length ≤ longRank := by omega
    have hbRank' : Nat.ble (2 * b.length) rank = true := by simpa only [Nat.ble_eq] using hbRank
    have hbLong' : Nat.ble (rank - b.length) longRank = true := by
      simpa only [Nat.ble_eq] using hbLong
    have hbOK : (b.contains 0 && Nat.ble (2 * b.length) rank &&
        Nat.ble (rank - b.length) longRank) = true := by
      simp only [hbz, hbRank', hbLong', Bool.true_and]
    rw [ite_eq_left hbOK, List.mem_map]
    exact ⟨d, List.mem_sublistsLen.mpr ⟨List.filter_sublist, by omega⟩, rfl⟩
  have hsame : sameLabels e (sumMask e ab.1 ab.2) c = true := by
    apply sameLabels_of_maskSet_eq
    rw [maskSet_sumMask, ham, hbm, hc]
  change (expandPairs e rank longRank c).all _ = true at hcheck
  have hlist := List.all_eq_true.mp hcheck ab hfound
  have : ab ∈ pairs := by simpa only [hsame, Bool.not_true, Bool.false_or,
    List.contains_iff_mem] using hlist
  exact ⟨ab, this, ham, hbm⟩

end Erdos361.Certificates.T4Receivers
