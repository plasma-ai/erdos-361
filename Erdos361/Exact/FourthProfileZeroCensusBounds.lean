module

public import Erdos361.Certificates.Row0Missing13.CensusBounds
public import Erdos361.Certificates.Row0Missing13.Rows
import all Erdos361.Certificates.Row0Missing13.CensusSearch
import all Erdos361.Certificates.Row0Missing13.CensusSound
import Erdos361.Certificates.Row0Missing13.CensusCases
import Erdos361.Certificates.Row0Missing13.WidthCases
import all Erdos361.Certificates.Row0Missing13.WidthSound
import Erdos361.Certificates.Row0Missing13.Width9_3
import Erdos361.Certificates.Row0Missing13.Width17_1
import Erdos361.Certificates.Row0Missing13.Width19_1
import Erdos361.Certificates.Row0Missing13.Width23_1
import Erdos361.Certificates.Row0Missing13.Width27_3
import Erdos361.Certificates.Row0Missing13.Width27_9
import Erdos361.Certificates.Row0Missing13.Width31_1
import Erdos361.Certificates.Row0Missing13.Width51_3
import Erdos361.Certificates.Dual
import Erdos361.Certificates.Kernel
import Erdos361.UpperBound.Rows.Row0.HallWidth
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.AddAut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict census bounds at the fourth join

The same search certificates exclude equality once all three terminal
tests give strict inequalities. For site and matching estimates this is
an arithmetic consequence of the order and rank restrictions. For the
split trees we check the cost of every dual leaf.
-/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.Row0Missing13.CensusKernel

/-- Equality in the site bound would force the order to be divisible by 172. -/
private theorem siteOK_strict {G : Type} [AddCommGroup G] [DecidableEq G] {A : Finset G} {b : G}
    {e R : ℕ} [NeZero e] {a : ℝ} {w : G → ℝ} (he : e ≤ 63)
    (hw : WidthsHold A b a w) (ha : minimum ≤ a)
    (hr : A.card ≤ R) (hc : siteOK e R = true) : ∑ x ∈ A, w x < (e : ℝ) / 30 := by
  simp only [siteOK, Nat.ble_eq, Nat.mul_eq] at hc
  have hcap : ∀ x ∈ A, w x ≤ (1720 : ℝ) / 7500 := by
    intro x hx
    have hs := hw.site x hx
    norm_num [cutoff, minimum] at hs ha
    linarith
  have hsum := Finset.sum_le_sum hcap
  have hR : (A.card : ℝ) ≤ R := by exact_mod_cast hr
  have hlt : 3440 * R < 500 * e := by
    apply lt_of_le_of_ne hc
    intro h
    have hd : 172 ∣ e := (by decide : Nat.Coprime 172 25).dvd_of_dvd_mul_left
      ⟨R, by omega⟩
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_neZero e) (by omega) hd
  have hcheck : (3440 : ℝ) * R < 500 * (e : ℝ) := by exact_mod_cast hlt
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

/-- The matching cost can attain its budget only at the excluded order seven. -/
private theorem rectCap_strict {G : Type} [AddCommGroup G] [DecidableEq G] {A : Finset G} {b : G}
    {e R : ℕ} [NeZero e] {a : ℝ} {w : G → ℝ} (he : e ≤ 63)
    (hne : ¬ e ∣ 60060) (hw : WidthsHold A b a w) (ha : minimum ≤ a)
    (hr : A.card ≤ R) (hRe : R ≤ rankCap e)
    (hcap : ∀ X Y : Finset G, X ⊆ A → Y ⊆ A → X + Y ⊆ A → X.card + Y.card ≤ rectCap e R) :
    ∑ x ∈ A, w x < (e : ℝ) / 30 := by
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
  have he0 := Nat.pos_of_neZero e
  have hrank : 4 * R ≤ e + 1 := by
    simp only [rankCap, doubleCap, nat_div, Nat.sub_eq, nat_mod, Nat.succ_eq_add_one] at hRe
    omega
  have hsub : 60 * R ≤ 500 * e := by omega
  have hdiv : C * 1690 ≤ 500 * e - 60 * R := by
    simpa only [C, rectCap, nat_div, Nat.sub_eq, Nat.mul_eq] using
      Nat.div_mul_le_self (500 * e - 60 * R) 1690
  have hnat : C * 1690 + 60 * R ≤ 500 * e := Nat.add_le_of_le_sub hsub hdiv
  have hn7 : e ≠ 7 := by
    rintro rfl
    exact hne (by decide)
  have hlt : C * 1690 + 60 * R < 500 * e := by
    apply lt_of_le_of_ne hnat
    intro h
    -- At equality, R - C is a multiple of 25, and both counts are below 25.
    have hdiff : 25 * (R + 27 * C) + C = 25 * (8 * e) + R := by omega
    have heq : R + 27 * C = 8 * e := by omega
    have hRC : R = C := by omega
    have hsmall : C ≤ 2 := by omega
    have hone : C = 1 := by omega
    omega
  have hreal : (C : ℝ) * 1690 + 60 * (R : ℝ) < 500 * (e : ℝ) := by exact_mod_cast hlt
  have hR : (A.card : ℝ) ≤ R := by exact_mod_cast hr
  norm_num [minimum, cutoff, Nat.cast_sub hrC] at hmatch
  linarith

end Erdos361.Certificates.Row0Missing13.CensusKernel

namespace Erdos361.Certificates.Row0Missing13

/-- Every leaf saves a positive amount against the scaled width budget. -/
private def strictCost (e : ℕ) : WidthTree → Bool
  | .dual scale rows =>
    Nat.blt (WidthKernel.cost rows) (Nat.mul scale (Nat.add (Nat.mul 250 e) 1720))
  | .split _ _ _ light heavy => strictCost e light && strictCost e heavy

namespace WidthKernel

/-- A checked dual bounds the sum of a nonnegative assignment satisfying its rows. -/
private theorem dualOK_strict {e : ℕ} {support : List ℕ} {path : List Row} {scale : ℕ}
    {rows : List (ℕ × Row)} {m : Variable → ℝ} (hm : ∀ v, 0 ≤ m v)
    (ha : ∀ row, available support path row = true → RowFits e support m row)
    (hc : dualOK e support path scale rows = true)
    (hcost : cost rows < scale * (250 * e + 1720)) :
    ∑ v ∈ (vars support).toFinset, m v < (e : ℝ) / 30 + 1720 / 7500 := by
  simp only [dualOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true,
    Nat.add_eq, Nat.mul_eq] at hc
  obtain ⟨⟨⟨hs, hrows⟩, hload⟩, -⟩ := hc
  have hs' : (0 : ℝ) < scale := by exact_mod_cast hs
  calc
    _ ≤ (rows.map fun p => ((p.1 : ℝ) / scale) * ((rhs p.2 : ℝ) / 7500)).sum := by
      apply sum_le_of_dual_finset (coeff := fun p => coeff e support p.2)
      · exact fun v _ => hm v
      · exact fun p _ => div_nonneg (Nat.cast_nonneg p.1) hs'.le
      · exact fun p hp => (ha p.2 (hrows p hp).2).linear
      · intro v hv
        rw [weighted_load, le_div_iff₀ hs']
        have h := hload v (List.mem_toFinset.mp hv)
        have h' : (scale : ℝ) + load (negative e support) v rows ≤ load positive v rows := by
          exact_mod_cast h
        linarith
    _ < _ := by
      rw [weighted_cost, div_lt_iff₀ (by positivity : (0 : ℝ) < scale * 7500)]
      have h' : (cost rows : ℝ) < scale * (250 * (e : ℝ) + 1720) := by exact_mod_cast hcost
      convert h' using 1
      ring

variable {e b : ℕ} {A : Finset (ZMod e)} {support : List ℕ} {a : ℝ} {w : ZMod e → ℝ}

/-- A checked tree bounds the assignment's sum given the rows on its path. -/
private theorem check_strict_aux [NeZero e]
    (hA : A = support.toFinset.image fun r : ℕ => (r : ZMod e)) (hr : ∀ r ∈ support, r < e)
    (hw : WidthsHold A (b : ZMod e) a w)
    (ha : minimum ≤ a) (has : a ≤ cutoff) (tree : WidthTree) (path : List Row)
    (hpath : ∀ row ∈ path, RowFits e support (mass a w) row)
    (h : tree.check e b support path = true) (hc : strictCost e tree = true) :
    ∑ v ∈ (vars support).toFinset, mass a w v < (e : ℝ) / 30 + 1720 / 7500 := by
  induction tree generalizing path with
  | dual scale rows =>
    exact dualOK_strict (mass_nonneg hw ha has) (base_sound hA hr hw ha has path hpath) h
      (by simpa only [strictCost, Nat.blt_eq, Nat.add_eq, Nat.mul_eq] using hc)
  | split x y rest light heavy ihl ihh =>
    simp only [WidthTree.check, Bool.and_eq_true] at h
    simp only [strictCost, Bool.and_eq_true] at hc
    rcases split_sound hA hr hw h.1.1 with hl | hh
    · exact ihl _ (by simpa only [List.mem_cons, forall_eq_or_imp] using And.intro hl hpath)
        h.1.2 hc.1
    · exact ihh _ (by simpa only [List.mem_cons, forall_eq_or_imp] using And.intro hh hpath)
        h.2 hc.2

end WidthKernel

/-- A checked target-word split tree bounds the total width of its support. -/
private theorem widthTree_strict {e b : ℕ} [NeZero e] {A : Finset (ZMod e)} {support : List ℕ}
    {a : ℝ} {w : ZMod e → ℝ} {tree : WidthTree}
    (hA : A = support.toFinset.image fun r : ℕ => (r : ZMod e)) (hAn : A.Nonempty)
    (hr : ∀ r ∈ support, r < e) (hw : WidthsHold A (b : ZMod e) a w)
    (ha : minimum ≤ a) (h : tree.check e b support = true) (hc : strictCost e tree = true) :
    ∑ z ∈ A, w z < (e : ℝ) / 30 := by
  obtain ⟨z, hz⟩ := hAn
  have has : a ≤ cutoff := by linarith [hw.site z hz, hw.nonneg z]
  have hbound := WidthKernel.check_strict_aux hA hr hw ha has tree [] (by simp) h hc
  rw [WidthKernel.sum_mass hA hr] at hbound
  norm_num [cutoff, minimum] at hbound
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
/-- Each listed mask has a checked split tree with strictly feasible costs. -/
private theorem widthCases_strict {e b mask : ℕ} (h : (e, b, mask) ∈ widthCases) :
    ∃ (support : List ℕ) (tree : WidthTree),
      CensusKernel.maskOf support = mask ∧ support.all (Nat.blt · e) = true ∧
        tree.check e b support = true ∧ strictCost e tree = true := by
  simp only [widthCases, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩
  · exact ⟨[0, 2], widthTree9_3_5,
      by decide +kernel, by decide +kernel, widthTree9_3_5_ok, by decide +kernel⟩
  · exact ⟨[0, 2, 3, 4], widthTree17_1_29,
      by decide +kernel, by decide +kernel, widthTree17_1_29_ok, by decide +kernel⟩
  · exact ⟨[0, 3, 7, 10], widthTree17_1_1161,
      by decide +kernel, by decide +kernel, widthTree17_1_1161_ok, by decide +kernel⟩
  · exact ⟨[0, 5, 7, 12], widthTree17_1_4257,
      by decide +kernel, by decide +kernel, widthTree17_1_4257_ok, by decide +kernel⟩
  · exact ⟨[0, 4, 8, 12], widthTree17_1_4369,
      by decide +kernel, by decide +kernel, widthTree17_1_4369_ok, by decide +kernel⟩
  · exact ⟨[0, 7, 10, 12], widthTree17_1_5249,
      by decide +kernel, by decide +kernel, widthTree17_1_5249_ok, by decide +kernel⟩
  · exact ⟨[0, 3, 8, 14], widthTree17_1_16649,
      by decide +kernel, by decide +kernel, widthTree17_1_16649_ok, by decide +kernel⟩
  · exact ⟨[0, 3, 11, 14], widthTree17_1_18441,
      by decide +kernel, by decide +kernel, widthTree17_1_18441_ok, by decide +kernel⟩
  · exact ⟨[0, 2, 4, 15], widthTree17_1_32789,
      by decide +kernel, by decide +kernel, widthTree17_1_32789_ok, by decide +kernel⟩
  · exact ⟨[0, 7, 8, 16], widthTree17_1_65921,
      by decide +kernel, by decide +kernel, widthTree17_1_65921_ok, by decide +kernel⟩
  · exact ⟨[0, 5, 11, 16], widthTree17_1_67617,
      by decide +kernel, by decide +kernel, widthTree17_1_67617_ok, by decide +kernel⟩
  · exact ⟨[0, 8, 15, 16], widthTree17_1_98561,
      by decide +kernel, by decide +kernel, widthTree17_1_98561_ok, by decide +kernel⟩
  · exact ⟨[0, 14, 15, 16], widthTree17_1_114689,
      by decide +kernel, by decide +kernel, widthTree17_1_114689_ok, by decide +kernel⟩
  · exact ⟨[0, 4, 7, 11, 15], widthTree19_1_34961,
      by decide +kernel, by decide +kernel, widthTree19_1_34961_ok, by decide +kernel⟩
  · exact ⟨[0, 3, 6, 9, 16], widthTree19_1_66121,
      by decide +kernel, by decide +kernel, widthTree19_1_66121_ok, by decide +kernel⟩
  · exact ⟨[0, 2, 4, 15, 17], widthTree19_1_163861,
      by decide +kernel, by decide +kernel, widthTree19_1_163861_ok, by decide +kernel⟩
  · exact ⟨[0, 8, 9, 17, 18], widthTree19_1_393985,
      by decide +kernel, by decide +kernel, widthTree19_1_393985_ok, by decide +kernel⟩
  · exact ⟨[0, 15, 16, 17, 18], widthTree19_1_491521,
      by decide +kernel, by decide +kernel, widthTree19_1_491521_ok, by decide +kernel⟩
  · exact ⟨[0, 2, 7, 9, 14, 16], widthTree23_1_82565,
      by decide +kernel, by decide +kernel, widthTree23_1_82565_ok, by decide +kernel⟩
  · exact ⟨[0, 4, 9, 13, 14, 18], widthTree23_1_287249,
      by decide +kernel, by decide +kernel, widthTree23_1_287249_ok, by decide +kernel⟩
  · exact ⟨[0, 5, 10, 13, 15, 18], widthTree23_1_304161,
      by decide +kernel, by decide +kernel, widthTree23_1_304161_ok, by decide +kernel⟩
  · exact ⟨[0, 4, 7, 11, 15, 19], widthTree23_1_559249,
      by decide +kernel, by decide +kernel, widthTree23_1_559249_ok, by decide +kernel⟩
  · exact ⟨[0, 9, 10, 11, 21, 22], widthTree23_1_6295041,
      by decide +kernel, by decide +kernel, widthTree23_1_6295041_ok, by decide +kernel⟩
  · exact ⟨[0, 18, 19, 20, 21, 22], widthTree23_1_8126465,
      by decide +kernel, by decide +kernel, widthTree23_1_8126465_ok, by decide +kernel⟩
  · exact ⟨[0, 2, 5, 7, 12, 17, 22], widthTree27_3_4329637,
      by decide +kernel, by decide +kernel, widthTree27_3_4329637_ok, by decide +kernel⟩
  · exact ⟨[0, 1, 2, 10, 11, 19, 20], widthTree27_9_1575943,
      by decide +kernel, by decide +kernel, widthTree27_9_1575943_ok, by decide +kernel⟩
  · exact ⟨[0, 5, 6, 11, 16, 17, 22], widthTree27_9_4393057,
      by decide +kernel, by decide +kernel, widthTree27_9_4393057_ok, by decide +kernel⟩
  · exact ⟨[0, 2, 4, 11, 13, 20, 22], widthTree27_9_5253141,
      by decide +kernel, by decide +kernel, widthTree27_9_5253141_ok, by decide +kernel⟩
  · exact ⟨[0, 5, 7, 12, 14, 19, 24, 26], widthTree31_1_84431009,
      by decide +kernel, by decide +kernel, widthTree31_1_84431009_ok, by decide +kernel⟩
  · exact ⟨[0, 3, 7, 10, 14, 17, 24, 27], widthTree31_1_151143561,
      by decide +kernel, by decide +kernel, widthTree31_1_151143561_ok, by decide +kernel⟩
  · exact ⟨[0, 3, 6, 9, 12, 15, 25, 28], widthTree31_1_302027337,
      by decide +kernel, by decide +kernel, widthTree31_1_302027337_ok, by decide +kernel⟩
  · exact ⟨[0, 2, 9, 11, 13, 20, 22, 29], widthTree31_1_542124549,
      by decide +kernel, by decide +kernel, widthTree31_1_542124549_ok, by decide +kernel⟩
  · exact ⟨[0, 5, 6, 12, 18, 24, 25, 30], widthTree31_1_1124339809,
      by decide +kernel, by decide +kernel, widthTree31_1_1124339809_ok, by decide +kernel⟩
  · exact ⟨[0, 5, 10, 15, 20, 25, 26, 30], widthTree31_1_1175487521,
      by decide +kernel, by decide +kernel, widthTree31_1_1175487521_ok, by decide +kernel⟩
  · exact ⟨[0, 12, 13, 14, 15, 28, 29, 30], widthTree31_1_1879109633,
      by decide +kernel, by decide +kernel, widthTree31_1_1879109633_ok, by decide +kernel⟩
  · exact ⟨[0, 24, 25, 26, 27, 28, 29, 30], widthTree31_1_2130706433,
      by decide +kernel, by decide +kernel, widthTree31_1_2130706433_ok, by decide +kernel⟩
  · exact ⟨[0, 2, 5, 7, 12, 17, 19, 24, 29, 34, 36, 41, 46], widthTree51_3_72654221086885,
      by decide +kernel, by decide +kernel, widthTree51_3_72654221086885_ok, by decide +kernel⟩
  · exact ⟨[0, 5, 6, 11, 12, 17, 23, 28, 29, 34, 40, 45, 46], widthTree51_3_106670621595745,
      by decide +kernel, by decide +kernel, widthTree51_3_106670621595745_ok, by decide +kernel⟩
  · exact ⟨[0, 4, 5, 9, 13, 17, 21, 26, 30, 34, 38, 43, 47], widthTree51_3_149826782241329,
      by decide +kernel, by decide +kernel, widthTree51_3_149826782241329_ok, by decide +kernel⟩
  · exact ⟨[0, 5, 8, 11, 14, 17, 25, 28, 31, 34, 42, 45, 48], widthTree51_3_321077024803105,
      by decide +kernel, by decide +kernel, widthTree51_3_321077024803105_ok, by decide +kernel⟩

end Erdos361.Certificates.Row0Missing13

namespace Erdos361.Certificates.Row0Missing13.CensusKernel

variable {e b : ℕ} [NeZero e]

/-- Scanning the children in order either bounds the widths or reaches a covering node. -/
private theorem strict_descend_aux {node : Node} {A : Finset (ZMod e)} {a : ℝ}
    {w : ZMod e → ℝ}
    (he : e ≤ 63) (hnode : Contains node A) (hw : WidthsHold A (b : ZMod e) a w) (ha : minimum ≤ a)
    (hneq : A ≠ decode e node.sums.one) (kids : List (ℕ × Sums))
    (hKids : ∀ p ∈ kids, p ∈ children e b node)
    (hcover : A ⊆ decode e node.sums.one ∪ decode e (maskOf (kids.map Prod.fst))) :
    (∑ z ∈ A, w z < (e : ℝ) / 30) ∨ ∃ next ∈ descendants e kids, Contains next A := by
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
      exact siteOK_strict he hw ha hcard hsite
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
private theorem strict_descend {node : Node} {A : Finset (ZMod e)} {a : ℝ} {w : ZMod e → ℝ}
    (he : e ≤ 63) (hb : b < e) (hnode : Contains node A) (hRank : A.card ≤ rankCap e)
    (hd : (A + A).card ≤ doubleCap e) (hmiss : (b : ZMod e) ∉ power 4 A)
    (hw : WidthsHold A (b : ZMod e) a w) (ha : minimum ≤ a)
    (hneq : A ≠ decode e node.sums.one) :
    (∑ z ∈ A, w z < (e : ℝ) / 30) ∨ ∃ next ∈ descendants e (children e b node), Contains next A :=
  strict_descend_aux he hnode hw ha hneq _ (fun _ h => h) (children_cover hb hnode hRank hd hmiss)

variable {A : Finset (ZMod e)} {a : ℝ} {w : ZMod e → ℝ}

/-- A bound on all width assignments for one listed support. -/
private def StrictMaskBound (e b mask : ℕ) : Prop :=
  ∀ (a : ℝ) (w : ZMod e → ℝ), (decode e mask).Nonempty → minimum ≤ a →
    WidthsHold (decode e mask) (b : ZMod e) a w → ∑ x ∈ decode e mask, w x < (e : ℝ) / 30

/-- A checked terminal action bounds the widths of the support equal to the prefix. -/
private theorem terminal_strict {sums : Sums} {action : Terminal} {widths : List ℕ}
    (he : e ≤ 63) (hne : ¬ e ∣ 60060) (hRank : A.card ≤ rankCap e)
    (hA : A.Nonempty) (hs : Represents sums A) (hw : WidthsHold A (b : ZMod e) a w)
    (ha : minimum ≤ a) (haper : Aperiodic (power 4 A))
    (hwidth : ∀ mask ∈ widths, StrictMaskBound e b mask)
    (h : terminalOK e b widths sums action = true) :
    ∑ x ∈ A, w x < (e : ℝ) / 30 := by
  have hcard : A.card = rank e sums.one := by rw [← hs.one, card_decode]
  have hrank : rank e sums.one ≤ rankCap e := by rwa [← hcard]
  cases action with
  | site => exact siteOK_strict he hw ha hcard.le h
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
    apply rectCap_strict he hne hw ha hcard.le hrank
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
    have hbound := hwidth representative hm a (fun x => w (f.symm x)) hn ha hw'
    rw [← hAA, Finset.sum_image f.injective.injOn] at hbound
    simpa only [AddEquiv.symm_apply_apply] using hbound

/-- A checked action either bounds the widths or passes a covering node to the next level. -/
private theorem advance_strict {node : Node} {action : Action} {following : List Node}
    {widths : List ℕ}
    (he : e ≤ 63) (hne : ¬ e ∣ 60060)
    (hb : b < e) (hAn : A.Nonempty) (hnode : Contains node A) (hRank : A.card ≤ rankCap e)
    (hd : (A + A).card ≤ doubleCap e) (hmiss : (b : ZMod e) ∉ power 4 A)
    (haper : Aperiodic (power 4 A)) (hw : WidthsHold A (b : ZMod e) a w) (ha : minimum ≤ a)
    (hwidth : ∀ mask ∈ widths, StrictMaskBound e b mask)
    (h : advance e b widths node action = some following) :
    (∑ x ∈ A, w x < (e : ℝ) / 30) ∨ ∃ next ∈ following, Contains next A := by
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
  have hmaxe : maximum ≤ rankCap e := min_le_left _ _
  cases action with
  | site =>
    have hc : siteOK e maximum = true := (cond_some h).1
    exact Or.inl (siteOK_strict he hw ha hrmax hc)
  | «prefix» edges =>
    have hc : matchingOK e node.sums.one pool edges = true ∧
        2 * maximum ≤ bound + edges.length := by
      simpa only [Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.add_eq] using (cond_some h).1
    left
    apply rectCap_strict he hne hw ha hrmax hmaxe
    intro X Y hX hY hXY
    have hk := matchingOK_sound hc.1 hnode.lower hAP hX hY hXY
    change X.card + Y.card ≤ bound
    omega
  | pool edges =>
    have hc : matchingOK e pool pool edges = true ∧
        2 * size ≤ bound + edges.length := by
      simpa only [Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.add_eq] using (cond_some h).1
    left
    apply rectCap_strict he hne hw ha hrmax hmaxe
    intro X Y hX hY hXY
    have hk := matchingOK_sound hc.1 Finset.Subset.rfl Finset.Subset.rfl
      (hX.trans hAP) (hY.trans hAP) (hXY.trans hAP)
    rw [hsize] at hk
    change X.card + Y.card ≤ bound
    omega
  | cosets =>
    have hc : cosetsOK e b node.sums pool maximum bound = true := (cond_some h).1
    exact Or.inl (rectCap_strict he hne hw ha hrmax hmaxe
      (cosetsOK_sound hnode.sums hnode.lower hAP hb hrmax hmiss hc))
  | grow terminal =>
    have hc : terminalOK e b widths node.sums terminal = true ∧ descendants e kids = following :=
      cond_some h
    by_cases hA : A = decode e node.sums.one
    · rw [hA] at hAn hw haper hRank ⊢
      exact Or.inl (terminal_strict he hne hRank hAn hnode.sums hw ha haper hwidth hc.1)
    · rw [← hc.2]
      exact strict_descend he hb hnode hRank hd hmiss hw ha hA

/-- A checked level passes a covering node on unless it bounds the widths. -/
private theorem advanceLevel_strict {frontier following : List Node} {level : List Action}
    {widths : List ℕ} (he : e ≤ 63) (hne : ¬ e ∣ 60060)
    (hb : b < e) (hAn : A.Nonempty) (hRank : A.card ≤ rankCap e)
    (hd : (A + A).card ≤ doubleCap e) (hmiss : (b : ZMod e) ∉ power 4 A)
    (haper : Aperiodic (power 4 A)) (hw : WidthsHold A (b : ZMod e) a w) (ha : minimum ≤ a)
    (hwidth : ∀ mask ∈ widths, StrictMaskBound e b mask)
    (h : advanceLevel e b widths frontier level = some following)
    (hfound : ∃ node ∈ frontier, Contains node A) :
    (∑ x ∈ A, w x < (e : ℝ) / 30) ∨ ∃ next ∈ following, Contains next A := by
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
          · rcases advance_strict he hne hb hAn hc hRank hd hmiss haper hw ha hwidth hFirst with
              h | ⟨n, hn, hfit⟩
            · exact Or.inl h
            · exact Or.inr ⟨n, List.mem_append_left _ hn, hfit⟩
          · rcases ih hRest ⟨node, hn, hc⟩ with h | ⟨n, hn, hfit⟩
            · exact Or.inl h
            · exact Or.inr ⟨n, List.mem_append_right _ hn, hfit⟩

/-- Checked levels from a covering frontier bound the widths. -/
private theorem checkLevels_strict {widths : List ℕ} {levels : List (List Action)}
    {frontier : List Node} (he : e ≤ 63) (hne : ¬ e ∣ 60060)
    (hb : b < e) (hAn : A.Nonempty) (hRank : A.card ≤ rankCap e)
    (hd : (A + A).card ≤ doubleCap e)
    (hmiss : (b : ZMod e) ∉ power 4 A) (haper : Aperiodic (power 4 A))
    (hw : WidthsHold A (b : ZMod e) a w) (ha : minimum ≤ a)
    (hwidth : ∀ mask ∈ widths, StrictMaskBound e b mask)
    (h : checkLevels e b widths levels frontier = true)
    (hfound : ∃ node ∈ frontier, Contains node A) : ∑ x ∈ A, w x < (e : ℝ) / 30 := by
  induction levels generalizing frontier with
  | nil =>
    cases frontier <;> simp_all [checkLevels]
  | cons level levels ih =>
    cases hs : advanceLevel e b widths frontier level with
    | none => simp [checkLevels, hs] at h
    | some next =>
      simp only [checkLevels, hs] at h
      rcases advanceLevel_strict he hne hb hAn hRank hd hmiss haper hw ha hwidth hs hfound with
        h | hnext
      · exact h
      · exact ih h hnext

/-- A checked census covers every admissible support of its order and target. -/
private theorem check_strict {widths : List ℕ} {levels : List (List Action)}
    (he : e ≤ 63) (hne : ¬ e ∣ 60060)
    (hb : b < e) (hgcd : Nat.gcd e 60060 ∣ b) (h0 : (0 : ZMod e) ∈ A)
    (hmiss : (b : ZMod e) ∉ power 4 A) (haper : Aperiodic (power 4 A))
    (hw : WidthsHold A (b : ZMod e) a w) (ha : minimum ≤ a)
    (hwidth : ∀ mask ∈ widths, StrictMaskBound e b mask) (h : check e b widths levels = true) :
    ∑ x ∈ A, w x < (e : ℝ) / 30 := by
  have hn : A.Nonempty := ⟨0, h0⟩
  have ⟨hd, hr⟩ := rank_bounds hgcd hn hmiss haper
  exact checkLevels_strict he hne hb hn hr hd hmiss haper hw ha hwidth h
    ⟨_, List.mem_cons_self, root_contains h0⟩

end Erdos361.Certificates.Row0Missing13.CensusKernel

namespace Erdos361.Certificates.Row0Missing13

open CensusKernel

/-- Every mask with a width tree satisfies the width bound. -/
private theorem widthMasks_strict {e b mask : ℕ} [NeZero e] (hm : mask ∈ widthMasks e b) :
    StrictMaskBound e b mask := by
  unfold widthMasks at hm
  obtain ⟨⟨d, c, value⟩, hc, he⟩ := List.mem_filterMap.mp hm
  cases hb : (Nat.beq d e && Nat.beq c b) with
  | false => simp [hb] at he
  | true =>
    simp only [hb, Bool.cond_true, Option.some.injEq] at he
    obtain ⟨hd, hcb⟩ : d = e ∧ c = b := by simpa [Nat.beq_eq] using hb
    subst d c value
    obtain ⟨support, tree, hmask, hs, htree, hcost⟩ := widthCases_strict hc
    have hs' : ∀ r ∈ support, r < e := by
      simpa only [List.all_eq_true, Nat.blt_eq] using hs
    intro a w hne ha hw
    have hA := decode_maskOf (e := e) support hs'
    rw [hmask] at hA
    exact widthTree_strict hA hne hs' hw ha htree hcost

/-- In every normalized bounded quotient of a multiple of `60060`, an aperiodic fourfold
that omits the target forces a strict width bound at cutoff `7/30`. -/
theorem missing13_width_strict {e b : ℕ} [NeZero e] {A : Finset (ZMod e)} {a : ℝ}
    {w : ZMod e → ℝ} (he : e ≤ 63) (hb : 0 < b) (hbe : b < e) (hdvd : b ∣ e)
    (hgcd : Nat.gcd e 60060 ∣ b) (h0 : (0 : ZMod e) ∈ A)
    (hmiss : (b : ZMod e) ∉ (A + A) + (A + A))
    (haper : Aperiodic ((A + A) + (A + A)))
    (ha : minimum ≤ a) (hw : WidthsHold A (b : ZMod e) a w) :
    ∑ z ∈ A, w z < (e : ℝ) / 30 := by
  obtain ⟨levels, hcheck⟩ := censusCases_sound (mem_pairs he hb hbe hdvd hgcd)
  rw [← power_four A] at hmiss haper
  have hne : ¬ e ∣ 60060 := by
    intro h
    rw [Nat.gcd_eq_left h] at hgcd
    exact hbe.not_ge (Nat.le_of_dvd hb hgcd)
  exact check_strict he hne hbe hgcd h0 hmiss haper hw ha
    (fun _ hm => widthMasks_strict hm) hcheck

end Erdos361.Certificates.Row0Missing13
