module

public import Erdos361.Exact.FourthProfileThirteenBoundedRect
public import Erdos361.Exact.FourthProfileThirteenBoundedWidth
import all Erdos361.Certificates.Row25Missing13.CensusSearch
import all Erdos361.Certificates.Row25Missing13.CensusSound
import Erdos361.Certificates.Row25Missing13.CensusCases
import Erdos361.Certificates.Kernel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.AddAut
import Mathlib.Tactic.Linarith

/-!
# Strict width bounds in the row-25 quotient census

Follow the checked search with a strict bound at each exit. A site
test can never be sharp below order 64. The rectangle and width
tree tests use the strict estimates for their respective supports.
-/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Reciprocal

open Certificates Row25Missing13 Row25Missing13.CensusKernel
open Row0Missing13 (toFinset_map_image)
open Row0Missing13.CensusKernel (Sums Node Represents Contains maskOf rank children rankCap
  doubleCap matchingOK cosetsOK power power_four decode card_decode decode_bit decode_maskOf
  decode_or decode_zero decode_rotate matchingOK_sound cosetsOK_sound children_cover)

variable {e b : ℕ} [NeZero e] {s : ℝ} {A : Finset (ZMod e)} {a : ℝ} {w : ZMod e → ℝ}

/-- The first endpoint inequality is strict because 73 cannot divide the order. -/
private theorem fourth_site_strict {R : ℕ} (he : e ≤ 63)
    (hlo : 41 / 180 ≤ s) (hhi : s ≤ 47 / 200)
    (hw : WidthsHold s A (b : ZMod e) a w) (ha : minimum ≤ a) (hr : A.card ≤ R)
    (hc : siteOK e R = true) : ∑ x ∈ A, w x < e * bound s := by
  have he₀ := Nat.pos_of_neZero e
  simp only [siteOK, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq] at hc
  have hcap : ∀ x ∈ A, w x ≤ s - 1 / 40 := by
    intro x hx
    have hs := hw.site x hx
    unfold minimum at ha
    linarith
  have hsum := Finset.sum_le_sum hcap
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hR : (A.card : ℝ) ≤ R := by exact_mod_cast hr
  have hlt : 73 * R < 12 * e := by
    apply lt_of_le_of_ne hc.1
    intro h
    have hd : 73 ∣ e := (by decide : Nat.Coprime 73 12).dvd_of_dvd_mul_left ⟨R, h.symm⟩
    exact Nat.not_dvd_of_pos_of_lt he₀ (by omega) hd
  have hlow : (73 : ℝ) * R < 12 * (e : ℝ) := by exact_mod_cast hlt
  have hhigh : (42 : ℝ) * R < 7 * (e : ℝ) := by
    exact_mod_cast (show 42 * R < 7 * e by omega)
  have hend := fourth_affine_pos (p := (R : ℝ) / 40 - e / 52) (q := 3 * e / 13 - R) hlo hhi
    (by linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hR (show 0 ≤ s - 1 / 40 by linarith)
  unfold bound
  linarith

/-- Scanning the children in order either bounds the widths or reaches a covering node. -/
private theorem fourth_descend {node : Node} (he : e ≤ 63)
    (hlo : 41 / 180 ≤ s) (hhi : s ≤ 47 / 200)
    (hnode : Contains node A) (hw : WidthsHold s A (b : ZMod e) a w) (ha : minimum ≤ a)
    (hneq : A ≠ decode e node.sums.one) (kids : List (ℕ × Sums))
    (hKids : ∀ p ∈ kids, p ∈ children e b node)
    (hcover : A ⊆ decode e node.sums.one ∪ decode e (maskOf (kids.map Prod.fst))) :
    (∑ z ∈ A, w z < e * bound s) ∨ ∃ next ∈ descendants e kids, Contains next A := by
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
      exact fourth_site_strict he hlo hhi hw ha hcard hsite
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

/-- A checked terminal action bounds the widths of the support equal to the prefix. -/
private theorem fourth_terminal {sums : Sums} {action : Terminal}
    (he : e ≤ 63) (hr : 4 * A.card ≤ e + 1)
    (hlo : 41 / 180 ≤ s) (hhi : s ≤ 47 / 200)
    (hA : A.Nonempty) (hs : Represents sums A) (hw : WidthsHold s A (b : ZMod e) a w)
    (ha : minimum ≤ a) (haper : Aperiodic (power 4 A))
    (h : terminalOK e b (widthMasks e b) sums action = true) :
    ∑ x ∈ A, w x < e * bound s := by
  have hcard : A.card = rank e sums.one := by rw [← hs.one, card_decode]
  have hrank : rank e sums.one ≤ e := by
    rw [← hcard]
    exact (Finset.card_le_univ A).trans (ZMod.card e).le
  cases action with
  | site => exact fourth_site_strict he hlo hhi hw ha hcard.le h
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
    apply fourth_rect_strict he hr hlo hhi hw ha hcard.le hrank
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
    have hbound := fourth_width_strict hm s a (fun x => w (f.symm x)) hlo hhi hn ha hw'
    rw [← hAA, Finset.sum_image f.injective.injOn] at hbound
    simpa only [AddEquiv.symm_apply_apply] using hbound

/-- A checked action either bounds the widths or passes a covering node to the next level. -/
private theorem fourth_advance {node : Node} {action : Action} {following : List Node}
    (he : e ≤ 63) (hlo : 41 / 180 ≤ s) (hhi : s ≤ 47 / 200)
    (hb : b < e) (hAn : A.Nonempty) (hnode : Contains node A) (hRank : A.card ≤ rankCap e)
    (hd : (A + A).card ≤ doubleCap e) (hmiss : (b : ZMod e) ∉ power 4 A)
    (haper : Aperiodic (power 4 A)) (hw : WidthsHold s A (b : ZMod e) a w) (ha : minimum ≤ a)
    (h : advance e b (widthMasks e b) node action = some following) :
    (∑ x ∈ A, w x < e * bound s) ∨ ∃ next ∈ following, Contains next A := by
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
  have hr : 4 * A.card ≤ e + 1 := by
    simp only [rankCap, doubleCap, nat_div, Nat.sub_eq, nat_mod, Nat.succ_eq_add_one] at hRank
    omega
  cases action with
  | site =>
    have hc : siteOK e maximum = true := (cond_some h).1
    exact Or.inl (fourth_site_strict he hlo hhi hw ha hrmax hc)
  | «prefix» edges =>
    have hc : matchingOK e node.sums.one pool edges = true ∧
        2 * maximum ≤ bound + edges.length := by
      simpa only [Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.add_eq] using (cond_some h).1
    left
    apply fourth_rect_strict he hr hlo hhi hw ha hrmax hmaxe
    intro X Y hX hY hXY
    have hk := matchingOK_sound hc.1 hnode.lower hAP hX hY hXY
    change X.card + Y.card ≤ bound
    omega
  | pool edges =>
    have hc : matchingOK e pool pool edges = true ∧
        2 * size ≤ bound + edges.length := by
      simpa only [Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.add_eq] using (cond_some h).1
    left
    apply fourth_rect_strict he hr hlo hhi hw ha hrmax hmaxe
    intro X Y hX hY hXY
    have hk := matchingOK_sound hc.1 Finset.Subset.rfl Finset.Subset.rfl
      (hX.trans hAP) (hY.trans hAP) (hXY.trans hAP)
    rw [hsize] at hk
    change X.card + Y.card ≤ bound
    omega
  | cosets =>
    have hc : cosetsOK e b node.sums pool maximum bound = true := (cond_some h).1
    exact Or.inl (fourth_rect_strict he hr hlo hhi hw ha hrmax hmaxe
      (cosetsOK_sound hnode.sums hnode.lower hAP hb hrmax hmiss hc))
  | grow terminal =>
    have hc : terminalOK e b (widthMasks e b) node.sums terminal = true ∧
        descendants e kids = following := cond_some h
    by_cases hA : A = decode e node.sums.one
    · rw [hA] at hAn hw haper hr ⊢
      exact Or.inl (fourth_terminal he hr hlo hhi hAn hnode.sums hw ha haper hc.1)
    · rw [← hc.2]
      exact fourth_descend he hlo hhi hnode hw ha hA _ (fun _ h => h)
        (children_cover hb hnode hRank hd hmiss)

/-- A checked level passes a covering node on unless it bounds the widths. -/
private theorem fourth_level {frontier following : List Node} {level : List Action}
    (he : e ≤ 63) (hlo : 41 / 180 ≤ s) (hhi : s ≤ 47 / 200)
    (hb : b < e) (hAn : A.Nonempty) (hRank : A.card ≤ rankCap e)
    (hd : (A + A).card ≤ doubleCap e) (hmiss : (b : ZMod e) ∉ power 4 A)
    (haper : Aperiodic (power 4 A)) (hw : WidthsHold s A (b : ZMod e) a w) (ha : minimum ≤ a)
    (h : advanceLevel e b (widthMasks e b) frontier level = some following)
    (hfound : ∃ node ∈ frontier, Contains node A) :
    (∑ x ∈ A, w x < e * bound s) ∨ ∃ next ∈ following, Contains next A := by
  induction frontier generalizing level following with
  | nil => simp at hfound
  | cons first frontier ih =>
    cases level with
    | nil => simp [advanceLevel] at h
    | cons action level =>
      simp only [advanceLevel] at h
      cases hFirst : advance e b (widthMasks e b) first action with
      | none => simp [hFirst] at h
      | some children =>
        cases hRest : advanceLevel e b (widthMasks e b) frontier level with
        | none => simp [hFirst, hRest] at h
        | some next =>
          have hf : children ++ next = following := by simpa [hFirst, hRest] using h
          subst hf
          obtain ⟨node, hnode, hc⟩ := hfound
          rcases List.mem_cons.mp hnode with rfl | hn
          · rcases fourth_advance he hlo hhi hb hAn hc hRank hd hmiss haper hw ha hFirst with
              h | ⟨n, hn, hfit⟩
            · exact Or.inl h
            · exact Or.inr ⟨n, List.mem_append_left _ hn, hfit⟩
          · rcases ih hRest ⟨node, hn, hc⟩ with h | ⟨n, hn, hfit⟩
            · exact Or.inl h
            · exact Or.inr ⟨n, List.mem_append_right _ hn, hfit⟩

/-- Checked levels from a covering frontier bound the widths. -/
private theorem fourth_levels (he : e ≤ 63) {levels : List (List Action)}
    {frontier : List Node} (hlo : 41 / 180 ≤ s) (hhi : s ≤ 47 / 200)
    (hb : b < e) (hAn : A.Nonempty) (hRank : A.card ≤ rankCap e)
    (hd : (A + A).card ≤ doubleCap e)
    (hmiss : (b : ZMod e) ∉ power 4 A) (haper : Aperiodic (power 4 A))
    (hw : WidthsHold s A (b : ZMod e) a w) (ha : minimum ≤ a)
    (h : checkLevels e b (widthMasks e b) levels frontier = true)
    (hfound : ∃ node ∈ frontier, Contains node A) : ∑ x ∈ A, w x < e * bound s := by
  induction levels generalizing frontier with
  | nil =>
    cases frontier <;> simp_all [checkLevels]
  | cons level levels ih =>
    cases hs : advanceLevel e b (widthMasks e b) frontier level with
    | none => simp [checkLevels, hs] at h
    | some next =>
      simp only [checkLevels, hs] at h
      rcases fourth_level he hlo hhi hb hAn hRank hd hmiss haper hw ha hs hfound with
        h | hnext
      · exact h
      · exact ih h hnext

/-- In every normalized bounded quotient of a multiple of `4620`, an aperiodic fourfold that
omits the target forces the strict bound `e * (3s - 1/4)/13` at every cutoff `s` of the
row. -/
theorem fourth_thirteen_census (hlo : 41 / 180 ≤ s) (hhi : s ≤ 47 / 200) (he : e ≤ 63)
    (hb : 0 < b) (hbe : b < e) (hdvd : b ∣ e) (hgcd : Nat.gcd e 4620 ∣ b) (h0 : (0 : ZMod e) ∈ A)
    (hmiss : (b : ZMod e) ∉ (A + A) + (A + A))
    (haper : Aperiodic ((A + A) + (A + A)))
    (ha : minimum ≤ a) (hw : WidthsHold s A (b : ZMod e) a w) :
    ∑ z ∈ A, w z < e * bound s := by
  obtain ⟨levels, hcheck⟩ := censusCases_sound (mem_pairs he hb hbe hdvd hgcd)
  rw [← power_four A] at hmiss haper
  have hn : A.Nonempty := ⟨0, h0⟩
  have ⟨hd, hr⟩ := rank_bounds hgcd hn hmiss haper
  exact fourth_levels he hlo hhi hbe hn hr hd hmiss haper hw ha hcheck
    ⟨_, List.mem_cons_self, root_contains h0⟩

end Erdos361.Reciprocal
