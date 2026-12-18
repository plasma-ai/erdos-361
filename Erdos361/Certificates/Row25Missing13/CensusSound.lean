module

public import Erdos361.Certificates.Row0Missing13.CensusCosets
public import Erdos361.Certificates.Row25Missing13.CensusBounds
public import Erdos361.Certificates.Row25Missing13.CensusSearch
import Erdos361.Certificates.Kernel
import Mathlib.Algebra.Ring.AddAut

/-! # Soundness of the row-25 bounded quotient census -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.Row25Missing13.CensusKernel

open Row0Missing13 (toFinset_map_image)
open Row0Missing13.CensusKernel (Sums Node Represents Contains bit bit_eq labels maskOf rank
  rotate children rankCap doubleCap matchingOK cosetsOK power decode mem_decode card_decode
  decode_bit decode_maskOf decode_or decode_rotate matchingOK_sound cosetsOK_sound
  children_cover)

variable {e b : ℕ} [NeZero e] {s : ℝ} {A : Finset (ZMod e)} {a : ℝ} {w : ZMod e → ℝ}

/-- A bound on all width assignments on the row for one listed support. -/
def MaskBound (e b mask : ℕ) : Prop :=
  ∀ (s a : ℝ) (w : ZMod e → ℝ), 41 / 180 ≤ s → s ≤ 47 / 200 → (decode e mask).Nonempty →
    minimum ≤ a → WidthsHold s (decode e mask) (b : ZMod e) a w →
      ∑ x ∈ decode e mask, w x ≤ e * bound s

/-- A checked terminal action bounds the widths of the support equal to the prefix. -/
private theorem terminal_sound {sums : Sums} {action : Terminal} {widths : List ℕ}
    (hlo : 41 / 180 ≤ s) (hhi : s ≤ 47 / 200)
    (hA : A.Nonempty) (hs : Represents sums A) (hw : WidthsHold s A (b : ZMod e) a w)
    (ha : minimum ≤ a) (haper : Aperiodic (power 4 A))
    (hwidth : ∀ mask ∈ widths, MaskBound e b mask)
    (h : terminalOK e b widths sums action = true) :
    ∑ x ∈ A, w x ≤ e * bound s := by
  have hcard : A.card = rank e sums.one := by rw [← hs.one, card_decode]
  have hrank : rank e sums.one ≤ e := by
    rw [← hcard]
    exact (Finset.card_le_univ A).trans (ZMod.card e).le
  cases action with
  | site => exact siteOK_sound hlo hhi hw ha hcard.le h
  | period step =>
    simp only [terminalOK, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    have hm : (step : ZMod e) +ᵥ power 4 A = power 4 A := by
      rw [← hs.four, ← decode_rotate hs.four_lt h.1.2, h.2]
    have hk := haper _ hm
    have hk' := congrArg ZMod.val hk
    rw [ZMod.val_cast_of_lt h.1.2, ZMod.val_zero] at hk'
    omega
  | matching edges =>
    simp only [terminalOK, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.add_eq] at h
    apply rectCap_sound hlo hhi hw ha hcard.le hrank
    intro X Y hX hY hXY
    have hk := matchingOK_sound h.1 hs.one.le hs.one.ge hX hY hXY
    omega
  | width unit representative =>
    simp only [terminalOK, Bool.and_eq_true, Nat.beq_eq, nat_mod, Nat.mul_eq,
      List.contains_eq_mem, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hu, hub⟩, himage⟩, hm⟩ := h
    let f := AddAut.mulRight (ZMod.unitOfCoprime unit hu)
    have hf (x : ZMod e) : f x = x * (unit : ZMod e) := by simp [f]
    have hfb : f (b : ZMod e) = b := by
      have hk := congrArg (fun n : ℕ => (n : ZMod e)) hub
      rw [hf, mul_comm]
      simpa only [ZMod.natCast_mod, Nat.cast_mul] using hk
    have hAA : A.image f = decode e representative := by
      rw [← himage, decode_maskOf _ (by
        intro x hx
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
        exact Nat.mod_lt _ (Nat.pos_of_neZero e)), ← hs.one, decode, toFinset_map_image,
        Finset.image_image, Finset.image_image]
      congr 1
      funext x
      simp [hf, ZMod.natCast_mod, Nat.cast_mul, mul_comm]
    have hn : (decode e representative).Nonempty := by rw [← hAA]; exact hA.image _
    have hw' := hw.image f
    rw [hAA, hfb] at hw'
    have hbound := hwidth representative hm s a (fun x => w (f.symm x)) hlo hhi hn ha hw'
    rw [← hAA, Finset.sum_image f.injective.injOn] at hbound
    simpa only [AddEquiv.symm_apply_apply] using hbound

/-- A conditional success fixes the condition and the result. -/
private theorem cond_some {p : Bool} {yes actual : List Node}
    (h : cond p (some yes) none = some actual) : p = true ∧ yes = actual := by
  cases p <;> simp_all

/-- A checked action either bounds the widths or passes a covering node to the next level. -/
private theorem advance_sound {node : Node} {action : Action} {following : List Node}
    {widths : List ℕ} (hlo : 41 / 180 ≤ s) (hhi : s ≤ 47 / 200)
    (hb : b < e) (hAn : A.Nonempty) (hnode : Contains node A) (hRank : A.card ≤ rankCap e)
    (hd : (A + A).card ≤ doubleCap e) (hmiss : (b : ZMod e) ∉ power 4 A)
    (haper : Aperiodic (power 4 A)) (hw : WidthsHold s A (b : ZMod e) a w) (ha : minimum ≤ a)
    (hwidth : ∀ mask ∈ widths, MaskBound e b mask)
    (h : advance e b widths node action = some following) :
    (∑ x ∈ A, w x ≤ e * bound s) ∨ ∃ next ∈ following, Contains next A := by
  let kids := children e b node
  let allowed := maskOf (kids.map Prod.fst)
  let pool := Nat.lor node.sums.one allowed
  let size := rank e pool
  let maximum := min (rankCap e) size
  let bound := rectCap e maximum
  have hAP : A ⊆ decode e pool := by
    change A ⊆ decode e (Nat.lor node.sums.one allowed)
    rw [decode_or]
    exact children_cover hb hnode hRank hd hmiss
  have hsize : (decode e pool).card = size := card_decode _
  have hrmax : A.card ≤ maximum := by
    exact le_min hRank ((Finset.card_le_card hAP).trans hsize.le)
  have hsize_le : size ≤ e := by
    rw [← hsize]
    exact (Finset.card_le_univ _).trans (ZMod.card e).le
  have hmaxe : maximum ≤ e := (min_le_right _ _).trans hsize_le
  cases action with
  | site =>
    have hc : siteOK e maximum = true := (cond_some h).1
    exact Or.inl (siteOK_sound hlo hhi hw ha hrmax hc)
  | «prefix» edges =>
    have hc : matchingOK e node.sums.one pool edges = true ∧
        2 * maximum ≤ bound + edges.length := by
      simpa only [Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.add_eq] using (cond_some h).1
    left
    apply rectCap_sound hlo hhi hw ha hrmax hmaxe
    intro X Y hX hY hXY
    have hk := matchingOK_sound hc.1 hnode.lower hAP hX hY hXY
    change X.card + Y.card ≤ bound
    omega
  | pool edges =>
    have hc : matchingOK e pool pool edges = true ∧
        2 * size ≤ bound + edges.length := by
      simpa only [Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.add_eq] using (cond_some h).1
    left
    apply rectCap_sound hlo hhi hw ha hrmax hmaxe
    intro X Y hX hY hXY
    have hk := matchingOK_sound hc.1 Finset.Subset.rfl Finset.Subset.rfl
      (hX.trans hAP) (hY.trans hAP) (hXY.trans hAP)
    rw [hsize] at hk
    change X.card + Y.card ≤ bound
    omega
  | cosets =>
    have hc : cosetsOK e b node.sums pool maximum bound = true := (cond_some h).1
    exact Or.inl (rectCap_sound hlo hhi hw ha hrmax hmaxe
      (cosetsOK_sound hnode.sums hnode.lower hAP hb hrmax hmiss hc))
  | grow terminal =>
    have hc : terminalOK e b widths node.sums terminal = true ∧ descendants e kids = following :=
      cond_some h
    by_cases hA : A = decode e node.sums.one
    · rw [hA] at hAn hw haper ⊢
      exact Or.inl (terminal_sound hlo hhi hAn hnode.sums hw ha haper hwidth hc.1)
    · rw [← hc.2]
      exact descend_or_bound hlo hhi hb hnode hRank hd hmiss hw ha hA

/-- A checked level passes a covering node on unless it bounds the widths. -/
private theorem advanceLevel_sound {frontier following : List Node} {level : List Action}
    {widths : List ℕ} (hlo : 41 / 180 ≤ s) (hhi : s ≤ 47 / 200)
    (hb : b < e) (hAn : A.Nonempty) (hRank : A.card ≤ rankCap e)
    (hd : (A + A).card ≤ doubleCap e) (hmiss : (b : ZMod e) ∉ power 4 A)
    (haper : Aperiodic (power 4 A)) (hw : WidthsHold s A (b : ZMod e) a w) (ha : minimum ≤ a)
    (hwidth : ∀ mask ∈ widths, MaskBound e b mask)
    (h : advanceLevel e b widths frontier level = some following)
    (hfound : ∃ node ∈ frontier, Contains node A) :
    (∑ x ∈ A, w x ≤ e * bound s) ∨ ∃ next ∈ following, Contains next A := by
  induction frontier generalizing level following with
  | nil => simp at hfound
  | cons first frontier ih =>
    cases level with
    | nil => simp [advanceLevel] at h
    | cons action level =>
      simp only [advanceLevel] at h
      cases hFirst : advance e b widths first action with
      | none => simp [hFirst] at h
      | some children =>
        cases hRest : advanceLevel e b widths frontier level with
        | none => simp [hFirst, hRest] at h
        | some next =>
          have hf : children ++ next = following := by simpa [hFirst, hRest] using h
          subst hf
          obtain ⟨node, hnode, hc⟩ := hfound
          rcases List.mem_cons.mp hnode with rfl | hn
          · rcases advance_sound hlo hhi hb hAn hc hRank hd hmiss haper hw ha hwidth hFirst with
              h | ⟨n, hn, hfit⟩
            · exact Or.inl h
            · exact Or.inr ⟨n, List.mem_append_left _ hn, hfit⟩
          · rcases ih hRest ⟨node, hn, hc⟩ with h | ⟨n, hn, hfit⟩
            · exact Or.inl h
            · exact Or.inr ⟨n, List.mem_append_right _ hn, hfit⟩

/-- Checked levels from a covering frontier bound the widths. -/
private theorem checkLevels_sound {widths : List ℕ} {levels : List (List Action)}
    {frontier : List Node} (hlo : 41 / 180 ≤ s) (hhi : s ≤ 47 / 200)
    (hb : b < e) (hAn : A.Nonempty) (hRank : A.card ≤ rankCap e)
    (hd : (A + A).card ≤ doubleCap e)
    (hmiss : (b : ZMod e) ∉ power 4 A) (haper : Aperiodic (power 4 A))
    (hw : WidthsHold s A (b : ZMod e) a w) (ha : minimum ≤ a)
    (hwidth : ∀ mask ∈ widths, MaskBound e b mask)
    (h : checkLevels e b widths levels frontier = true)
    (hfound : ∃ node ∈ frontier, Contains node A) : ∑ x ∈ A, w x ≤ e * bound s := by
  induction levels generalizing frontier with
  | nil =>
    cases frontier <;> simp_all [checkLevels]
  | cons level levels ih =>
    cases hs : advanceLevel e b widths frontier level with
    | none => simp [checkLevels, hs] at h
    | some next =>
      simp only [checkLevels, hs] at h
      rcases advanceLevel_sound hlo hhi hb hAn hRank hd hmiss haper hw ha hwidth hs hfound with
        h | hnext
      · exact h
      · exact ih h hnext

/-- The root node covers every support containing zero. -/
private theorem root_contains (h0 : (0 : ZMod e) ∈ A) :
    Contains ⟨⟨1, 1, 1, 1⟩, Nat.xor (Nat.sub (bit e) 1) 1⟩ A := by
  have h1 : decode e 1 = {(0 : ZMod e)} := by
    convert decode_bit (e := e) (x := 0) (Nat.pos_of_neZero e) using 1 <;> simp [bit_eq]
  have hlt : 1 < 2 ^ e := Nat.one_lt_two_pow (Nat.pos_of_neZero e).ne'
  refine ⟨?_, by rw [h1]; exact Finset.singleton_subset_iff.mpr h0, ?_⟩
  · rw [h1]
    exact ⟨h1, by simp [h1, power, Finset.singleton_add_singleton],
      by simp [h1, power, Finset.singleton_add_singleton],
      by simp [h1, power, Finset.singleton_add_singleton], hlt, hlt, hlt, hlt⟩
  · intro z hz
    by_cases h : z = 0
    · exact Finset.mem_union_left _ (by simpa [h1] using h)
    · apply Finset.mem_union_right _
      have hz' : z.val ≠ 0 := fun hh => h (ZMod.val_injective e (by simpa using hh))
      have h1v : (1 : ℕ).testBit z.val = false := by
        cases hv : (1 : ℕ).testBit z.val
        · rfl
        · exact absurd (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hv) hz'
      change _ ∈ decode e (Nat.xor (Nat.sub (bit e) 1) 1)
      rw [mem_decode, nat_xor, Nat.sub_eq, bit_eq, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
        h1v]
      simp [z.val_lt]

/-- A checked census covers every admissible support of its order and target. -/
theorem check_sound {widths : List ℕ} {levels : List (List Action)}
    (hlo : 41 / 180 ≤ s) (hhi : s ≤ 47 / 200)
    (hb : b < e) (hgcd : Nat.gcd e 4620 ∣ b) (h0 : (0 : ZMod e) ∈ A)
    (hmiss : (b : ZMod e) ∉ power 4 A) (haper : Aperiodic (power 4 A))
    (hw : WidthsHold s A (b : ZMod e) a w) (ha : minimum ≤ a)
    (hwidth : ∀ mask ∈ widths, MaskBound e b mask) (h : check e b widths levels = true) :
    ∑ x ∈ A, w x ≤ e * bound s := by
  have hn : A.Nonempty := ⟨0, h0⟩
  have ⟨hd, hr⟩ := rank_bounds hgcd hn hmiss haper
  exact checkLevels_sound hlo hhi hb hn hr hd hmiss haper hw ha hwidth h
    ⟨_, List.mem_cons_self, root_contains h0⟩

end Erdos361.Certificates.Row25Missing13.CensusKernel
