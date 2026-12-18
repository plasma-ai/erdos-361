module

public import Erdos361.Certificates.Row25Missing13.WidthCases
public import Erdos361.Certificates.Row25Missing13.CensusSound
import all Erdos361.Certificates.Row25Missing13.WidthSound
import Erdos361.Certificates.Row25Missing13.Width9_3
import Erdos361.Certificates.Row25Missing13.Width19_1
import Erdos361.Certificates.Row25Missing13.Width23_1
import Erdos361.Certificates.Row25Missing13.Width39_3
import Erdos361.Certificates.Dual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict costs for the bounded order-thirteen width trees

The checked trees already supply the applicable rows and their
coefficient loads. At every leaf the weighted cost is strictly
less than the target, including at both ends of the cutoff range.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates Row25Missing13 Row25Missing13.WidthKernel
open Row0Missing13.CensusKernel (decode decode_maskOf)

private def fourthCosts (e : ℕ) : WidthTree → Bool
  | .dual scale rows => Nat.blt (cost rows) (scale * (63 * e + 378))
  | .split _ _ _ light heavy => fourthCosts e light && fourthCosts e heavy

/-- A checked dual bounds the weighted sum of a nonnegative assignment satisfying its rows. -/
private theorem fourth_dual_strict {e : ℕ} {support : List ℕ} {path : List Row} {scale : ℕ}
    {rows : List (ℕ × Row)} {m : Variable → ℝ} (hm : ∀ v, 0 ≤ m v)
    (ha : ∀ row, available support path row = true → RowFits e support m row)
    (hc : dualOK e support path scale rows = true)
    (hstrict : cost rows < scale * (63 * e + 378)) :
    ∑ v ∈ (vars support).toFinset, (weight e v : ℝ) / 13 * m v <
      (63 * (e : ℝ) + 378) / 1800 := by
  simp only [dualOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true,
    Nat.add_eq, Nat.mul_eq] at hc
  obtain ⟨⟨⟨hs, hrows⟩, hload⟩, -⟩ := hc
  have hs' : (0 : ℝ) < scale := by exact_mod_cast hs
  let y (p : ℕ × Row) : ℝ := (p.1 : ℝ) / scale
  have hy (p : ℕ × Row) : 0 ≤ y p := div_nonneg (Nat.cast_nonneg p.1) hs'.le
  calc
    _ ≤ ∑ v ∈ (vars support).toFinset,
          (rows.map fun p => y p * coeff e support p.2 v).sum * m v := by
      refine Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_right ?_ (hm v)
      rw [weighted_load, le_div_iff₀ hs']
      have h := hload v (List.mem_toFinset.mp hv)
      have h' : (scale : ℝ) * weight e v + 13 * load (negative e support) v rows ≤
          13 * load positive v rows := by
        exact_mod_cast h
      linarith
    _ = (rows.map fun p => y p * ∑ v ∈ (vars support).toFinset,
          coeff e support p.2 v * m v).sum :=
      sum_load_mul_finset rows _ y (fun p => coeff e support p.2) m
    _ ≤ (rows.map fun p => y p * ((rhs p.2 : ℝ) / 1800)).sum :=
      List.sum_le_sum fun p hp =>
        mul_le_mul_of_nonneg_left (ha p.2 (hrows p hp).2).linear (hy p)
    _ < _ := by
      rw [weighted_cost, div_lt_iff₀ (by positivity : (0 : ℝ) < scale * 1800)]
      have h' : (cost rows : ℝ) < scale * (63 * (e : ℝ) + 378) := by exact_mod_cast hstrict
      convert h' using 1
      field_simp

variable {e b : ℕ} {s : ℝ} {A : Finset (ZMod e)} {support : List ℕ} {a : ℝ} {w : ZMod e → ℝ}

/-- A checked tree bounds the assignment's weighted sum given the rows on its path. -/
private theorem fourth_tree_strict [NeZero e] (hlo : 41 / 180 ≤ s) (hhi : s ≤ 47 / 200)
    (hA : A = support.toFinset.image fun r : ℕ => (r : ZMod e)) (hr : ∀ r ∈ support, r < e)
    (hw : WidthsHold s A (b : ZMod e) a w)
    (ha : minimum ≤ a) (has : a ≤ s) (tree : WidthTree) (path : List Row)
    (hpath : ∀ row ∈ path, RowFits e support (mass s a w) row)
    (h : tree.check e b support path = true) (hc : fourthCosts e tree = true) :
    ∑ v ∈ (vars support).toFinset, (weight e v : ℝ) / 13 * mass s a w v <
      (63 * (e : ℝ) + 378) / 1800 := by
  induction tree generalizing path with
  | dual scale rows =>
    refine fourth_dual_strict (mass_nonneg hhi hw ha has)
      (base_sound hlo hhi hA hr hw ha has path hpath) h ?_
    simpa only [fourthCosts, Nat.blt_eq] using hc
  | split x y rest light heavy ihl ihh =>
    simp only [WidthTree.check, Bool.and_eq_true] at h
    simp only [fourthCosts, Bool.and_eq_true] at hc
    rcases split_sound hA hr hw h.1.1 with hl | hh
    · exact ihl _ (by simpa only [List.mem_cons, forall_eq_or_imp] using And.intro hl hpath)
        h.1.2 hc.1
    · exact ihh _ (by simpa only [List.mem_cons, forall_eq_or_imp] using And.intro hh hpath)
        h.2 hc.2

/-- Each listed mask has a checked width split tree on its reduced labels. -/
private theorem fourth_costs_strict {e b mask : ℕ} (h : (e, b, mask) ∈ widthCases) :
    ∃ (support : List ℕ) (tree : WidthTree),
      Row0Missing13.CensusKernel.maskOf support = mask ∧ support.all (Nat.blt · e) = true ∧
        tree.check e b support = true ∧ fourthCosts e tree = true := by
  simp only [widthCases, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨[0, 2], widthTree9_3_5,
      by decide +kernel, by decide +kernel, widthTree9_3_5_ok, by decide +kernel⟩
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
  · exact ⟨[0, 4, 5, 9, 13, 18, 22, 26, 31, 35], widthTree39_3_36578796081,
      by decide +kernel, by decide +kernel, widthTree39_3_36578796081_ok, by decide +kernel⟩
  · exact ⟨[0, 4, 7, 10, 13, 20, 23, 26, 33, 36], widthTree39_3_77385966737,
      by decide +kernel, by decide +kernel, widthTree39_3_77385966737_ok, by decide +kernel⟩
  · exact ⟨[0, 2, 4, 11, 13, 15, 24, 26, 28, 37], widthTree39_3_137791318037,
      by decide +kernel, by decide +kernel, widthTree39_3_137791318037_ok, by decide +kernel⟩

/-- Every mask with a width tree satisfies the width bound. -/
theorem fourth_width_strict {e b mask : ℕ} [NeZero e] (hm : mask ∈ widthMasks e b) :
    ∀ (s a : ℝ) (w : ZMod e → ℝ), 41 / 180 ≤ s → s ≤ 47 / 200 → (decode e mask).Nonempty →
      minimum ≤ a → WidthsHold s (decode e mask) (b : ZMod e) a w →
        ∑ x ∈ decode e mask, w x < e * bound s := by
  unfold widthMasks at hm
  obtain ⟨⟨d, c, value⟩, hc, he⟩ := List.mem_filterMap.mp hm
  cases hb : (Nat.beq d e && Nat.beq c b) with
  | false => simp [hb] at he
  | true =>
    simp only [hb, Bool.cond_true, Option.some.injEq] at he
    obtain ⟨hd, hcb⟩ : d = e ∧ c = b := by simpa [Nat.beq_eq] using hb
    subst d c value
    obtain ⟨support, tree, hmask, hs, htree, hcost⟩ := fourth_costs_strict hc
    have hs' : ∀ r ∈ support, r < e := by
      simpa only [List.all_eq_true, Nat.blt_eq] using hs
    intro s a w hlo hhi hne ha hw
    have hA := decode_maskOf (e := e) support hs'
    rw [hmask] at hA
    obtain ⟨z, hz⟩ := hne
    have has : a ≤ s := by linarith [hw.site z hz, hw.nonneg z]
    have hbound := fourth_tree_strict hlo hhi hA hs' hw ha has tree [] (by simp) htree hcost
    rw [sum_mass hA hs'] at hbound
    norm_num [minimum] at hbound
    unfold bound
    linarith

end Erdos361.Reciprocal
