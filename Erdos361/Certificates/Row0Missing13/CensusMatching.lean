module

public import Erdos361.Certificates.Row0Missing13.CensusMasks
public import Erdos361.Certificates.Row0Missing13.Rows
import Erdos361.Certificates.Kernel
import Erdos361.UpperBound.Rows.Row0.HallWidth
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Width bounds from site counts and witnessed matchings -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.Row0Missing13.CensusKernel

/-- The width sum is bounded when the site bound holds at an upper bound on the rank. -/
theorem siteOK_sound {G : Type} [AddCommGroup G] [DecidableEq G] {A : Finset G} {b : G}
    {e R : ℕ} {a : ℝ} {w : G → ℝ} (hw : WidthsHold A b a w) (ha : minimum ≤ a)
    (hr : A.card ≤ R) (hc : siteOK e R = true) : ∑ x ∈ A, w x ≤ (e : ℝ) / 30 := by
  simp only [siteOK, Nat.ble_eq, Nat.mul_eq] at hc
  have hcap : ∀ x ∈ A, w x ≤ (1720 : ℝ) / 7500 := by
    intro x hx
    have hs := hw.site x hx
    norm_num [cutoff, minimum] at hs ha
    linarith
  have hsum := Finset.sum_le_sum hcap
  have hR : (A.card : ℝ) ≤ R := by exact_mod_cast hr
  have hcheck : (3440 : ℝ) * R ≤ 500 * (e : ℝ) := by exact_mod_cast hc
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

/-- A rectangle cap at an upper rank estimate suffices for the required width bound. -/
theorem rectCap_sound {G : Type} [AddCommGroup G] [DecidableEq G] {A : Finset G} {b : G}
    {e R : ℕ} {a : ℝ} {w : G → ℝ} (hw : WidthsHold A b a w) (ha : minimum ≤ a)
    (hr : A.card ≤ R) (hRe : R ≤ e)
    (hcap : ∀ X Y : Finset G, X ⊆ A → Y ⊆ A → X + Y ⊆ A → X.card + Y.card ≤ rectCap e R) :
    ∑ x ∈ A, w x ≤ (e : ℝ) / 30 := by
  let C := rectCap e R
  have hrC : A.card ≤ C := by
    simpa [C] using hcap A ∅ Finset.Subset.rfl (Finset.empty_subset _) (by simp)
  have hsite : ∀ x ∈ A, w x ≤ cutoff - minimum := fun x hx => (hw.site x hx).trans (by linarith)
  have hedge (x : G) (hx : x ∈ A) (y : G) (hy : y ∈ A) (hn : x + y ∉ A) :
      w x + w y ≤ cutoff := by
    simpa [hw.offSupport _ hn] using hw.translation x hx y hy
  have hmatch := Erdos361.Row0.hall_width (C := A) (d := C - A.card) (a := minimum) (s := cutoff)
    (by norm_num [minimum, cutoff])
    (by intro X Y hX hY hXY; rw [Nat.add_sub_of_le hrC]; exact hcap X Y hX hY hXY) hsite hedge
  have hsub : 60 * R ≤ 500 * e := by omega
  have hdiv : C * 1690 ≤ 500 * e - 60 * R := by
    simpa only [C, rectCap, nat_div, Nat.sub_eq, Nat.mul_eq] using
      Nat.div_mul_le_self (500 * e - 60 * R) 1690
  have hnat : C * 1690 + 60 * R ≤ 500 * e := Nat.add_le_of_le_sub hsub hdiv
  have hreal : (C : ℝ) * 1690 + 60 * (R : ℝ) ≤ 500 * (e : ℝ) := by exact_mod_cast hnat
  have hR : (A.card : ℝ) ≤ R := by exact_mod_cast hr
  norm_num [minimum, cutoff, Nat.cast_sub hrC] at hmatch
  linarith

/-- A matching edge lies in the vertices and its sum misses the possible support. -/
private def EdgeFits (e vertices possible : ℕ) (p : ℕ × ℕ) : Prop :=
  p.1 < e ∧ p.2 < e ∧ vertices.testBit p.1 = true ∧ vertices.testBit p.2 = true ∧
    possible.testBit ((p.1 + p.2) % e) = false

/-- A passing scan gives fitting edges with distinct endpoints on each side. -/
private theorem scan_sound {e vertices possible : ℕ} {edges : Edges} {left right : ℕ}
    (h : matchingScan e vertices possible edges left right = true) :
    (∀ p ∈ edges, EdgeFits e vertices possible p ∧ left.testBit p.1 = false ∧
      right.testBit p.2 = false) ∧
    edges.Pairwise (fun p q => p.1 ≠ q.1 ∧ p.2 ≠ q.2) := by
  induction edges generalizing left right with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    simp only [matchingScan, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq,
      nat_mod, Nat.add_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hvx⟩, hvy⟩, hleft⟩, hright⟩, hmiss⟩, hrest⟩ := h
    obtain ⟨hterms, hpairs⟩ := ih hrest
    have hr (p : ℕ × ℕ) (hp : p ∈ rest) :
        EdgeFits e vertices possible p ∧ (left.testBit p.1 = false ∧ ¬x = p.1) ∧
          right.testBit p.2 = false ∧ ¬y = p.2 := by
      simpa [nat_lor, Nat.testBit_or, bit_eq, Nat.testBit_two_pow, Bool.or_eq_false_iff] using
        hterms p hp
    refine ⟨?_, List.pairwise_cons.mpr
      ⟨fun p hp => ⟨(hr p hp).2.1.2, (hr p hp).2.2.2⟩, hpairs⟩⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨⟨hx, hy, hvx, hvy, hmiss⟩, hleft, hright⟩
    · exact ⟨(hr p hp).1, (hr p hp).2.1.1, (hr p hp).2.2.1⟩

/-- Passing matching edges give an injective partner map with sums off the support. -/
private theorem edge_match {e vertices sums : ℕ} [NeZero e] {edges : Edges}
    (h : matchingOK e vertices sums edges = true) :
    ∃ D : Finset (ZMod e), ∃ p : ZMod e → ZMod e,
      D.card = edges.length ∧ D ⊆ decode e vertices ∧ Set.InjOn p D ∧
        (∀ x ∈ D, p x ∈ decode e vertices) ∧ (∀ x ∈ D, x + p x ∉ decode e sums) := by
  classical
  obtain ⟨hfits, hpair⟩ := scan_sound h
  let L := edges.map fun p => ((p.1 : ZMod e), (p.2 : ZMod e))
  have hL : L.Pairwise (fun p q => p.1 ≠ q.1 ∧ p.2 ≠ q.2) := by
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ hpair
    intro x y hx hy hxy
    exact ⟨fun h => hxy.1 (by
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_cast_of_lt (hfits x hx).1.1, ZMod.val_cast_of_lt (hfits y hy).1.1] at hv),
      fun h => hxy.2 (by
        have hv := congrArg ZMod.val h
        rwa [ZMod.val_cast_of_lt (hfits x hx).1.2.1,
          ZMod.val_cast_of_lt (hfits y hy).1.2.1] at hv)⟩
  let D := (L.map Prod.fst).toFinset
  have hDn : (L.map Prod.fst).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact hL.imp fun h => h.1
  have hF (x : ZMod e) (hx : x ∈ D) : ∃ y, (x, y) ∈ L := by
    obtain ⟨⟨z, y⟩, hz, hzx⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact ⟨y, by simpa [← hzx] using hz⟩
  let p (x : ZMod e) : ZMod e := if hx : x ∈ D then (hF x hx).choose else 0
  have hp (x : ZMod e) (hx : x ∈ D) : (x, p x) ∈ L := by
    simpa [p, hx] using (hF x hx).choose_spec
  have hf (x y : ZMod e) (hxy : (x, y) ∈ L) :
      x ∈ decode e vertices ∧ y ∈ decode e vertices ∧ x + y ∉ decode e sums := by
    obtain ⟨⟨r, s⟩, hcoord, heq⟩ := List.mem_map.mp hxy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have fit := (hfits _ hcoord).1
    have hsum : (((r + s) % e : ℕ) : ZMod e) = (r : ZMod e) + s := by
      rw [ZMod.natCast_mod, Nat.cast_add]
    refine ⟨(natCast_mem_decode fit.1).mpr fit.2.2.1,
      (natCast_mem_decode fit.2.1).mpr fit.2.2.2.1, ?_⟩
    rw [← hsum, natCast_mem_decode (Nat.mod_lt _ (Nat.pos_of_neZero e)), fit.2.2.2.2]
    decide
  have hDcard : D.card = edges.length := by
    change (L.map Prod.fst).toFinset.card = _
    rw [List.toFinset_card_of_nodup hDn]
    simp [L]
  refine ⟨D, p, hDcard,
    fun x hx => (hf x (p x) (hp x hx)).1, ?_,
    fun x hx => (hf x (p x) (hp x hx)).2.1, fun x hx => (hf x (p x) (hp x hx)).2.2⟩
  intro x hx y hy heq
  by_contra hne
  have hpairne : (x, p x) ≠ (y, p y) := fun h => hne (congrArg Prod.fst h)
  have : Std.Symm (fun p q : ZMod e × ZMod e => p.1 ≠ q.1 ∧ p.2 ≠ q.2) :=
    ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  have hr := hL.forall (hp x hx) (hp y hy) hpairne
  exact hr.2 heq

/-- Witnessed matching edges bound every rectangle in the specified support. -/
theorem matchingOK_sound {e vertices sums : ℕ} [NeZero e] {edges : Edges}
    {A X Y : Finset (ZMod e)} (h : matchingOK e vertices sums edges = true)
    (hv : decode e vertices ⊆ A) (hs : A ⊆ decode e sums)
    (hX : X ⊆ A) (hY : Y ⊆ A) (hXY : X + Y ⊆ A) :
    X.card + Y.card + edges.length ≤ 2 * A.card := by
  obtain ⟨D, p, hDcard, hD, hinj, hpD, hpedge⟩ := edge_match h
  have hDA : D ⊆ A := hD.trans hv
  have hb := Erdos361.Row0.hallRect_card_le_of_matching hDA hinj
    (fun x hx => hv (hpD x hx)) (fun x hx ha => hpedge x hx (hs ha)) hX hY hXY
  have hcard := Finset.card_le_card hDA
  omega

end Erdos361.Certificates.Row0Missing13.CensusKernel
