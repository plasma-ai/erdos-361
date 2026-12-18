module

public import Erdos361.Certificates.Row3Direct.Checker
public import Erdos361.Certificates.Cert4A.Sound
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.ZMod.Basic
import Erdos361.Certificates.Dual
import Erdos361.Certificates.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Soundness of the checker of the direct classes

`bound_of_blocks`: if the blocks of an index `e` list the cores of `Cert4A.Kernel.cores` and pass
`blockOK`, then every branch `(C, Π)` of that index has objective at most `μ = 3/55`: least
heights `a₀ ≤ λ_r ≤ c` of the labels of `Π` that satisfy the pure and mixed height conditions
have `(c - a₀ + ∑_{r ∈ Π} (c - λ_r))/e ≤ μ`.

A set of residues enters the checker as the increasing list of their values, `Cert4A.labels`,
and the branch of a set `Π` is found as in `Cert4A`. Its certificate applies by
`sum_le_of_dual_finset` to the widths `c - λ_r`, one variable for each label of `Π`: each certified
row is an instance of a height condition, and its right side, in units of `1/220000`, is the right
side of that condition.
-/

@[expose] public section

namespace Erdos361.Certificates.Row3Direct

open Cert4A

namespace Kernel

/-- The load of a label, divided by the common denominator, is the weighted sum of the
coefficients. -/
theorem load_div (rows : List Row) (scale x : ℕ) :
    (rows.map fun r => ((r.weight : ℚ) / scale) * (coeff r x : ℚ)).sum =
      (load x rows : ℚ) / scale := by
  induction rows with
  | nil => simp [load]
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, ih, load, Nat.add_eq, Nat.mul_eq]
    push_cast
    ring

/-- The cost, divided by `220000` and the common denominator, is the weighted sum of the right
sides. -/
theorem cost_div (rows : List Row) (scale : ℕ) :
    (rows.map fun r => ((r.weight : ℚ) / scale) * ((rhs r : ℚ) / 220000)).sum =
      (cost rows : ℚ) / (220000 * scale) := by
  induction rows with
  | nil => simp [cost]
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, ih, cost, Nat.add_eq, Nat.mul_eq]
    push_cast
    ring

/-- A coefficient that is `a` on one member `r` of `s` picks out `a` times its value. -/
theorem sum_cond {s : Finset ℕ} {r : ℕ} (hr : r ∈ s) (a : ℕ) (f : ℕ → ℚ) :
    ∑ x ∈ s, ((cond (Nat.beq x r) a 0 : ℕ) : ℚ) * f x = a * f r := by
  simp only [cond_beq, Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    hr, ↓reduceIte]

end Kernel

variable {e : ℕ} [NeZero e]

/-- Every row that passes `rowOK` holds for the widths of least heights that satisfy the height
conditions. -/
theorem row_sound {bn : ℕ} {b : ZMod e} (hb : (bn : ZMod e) = b) {C Q : Finset (ZMod e)}
    {lam : ZMod e → ℚ} (hlam : ∀ r ∈ Q, 1099 / 20000 ≤ lam r ∧ lam r ≤ 67 / 220)
    (hpure : ∀ r ∈ Q, ∀ h : ℕ, 1 ≤ h → h ≤ e → b - h * r ∈ C → 1 / 2 + 1099 / 20000 ≤ h * lam r)
    (hmixed : ∀ r ∈ Q, ∀ t ∈ Q, r ≠ t → ∀ h k : ℕ, 1 ≤ h → 1 ≤ k → h + k ≤ 9 →
      b - h * r - k * t ∈ C → 1 / 2 + 1099 / 20000 ≤ h * lam r + k * lam t)
    {r : Row} (hr : Kernel.rowOK e bn (labels C) (labels Q) r = true) :
    ∑ x ∈ (labels Q).toFinset, (Kernel.coeff r x : ℚ) * (67 / 220 - lam (x : ZMod e)) ≤
      (Kernel.rhs r : ℚ) / 220000 := by
  obtain ⟨family, r, t, h, k, weight⟩ := r
  cases family with
  | floor =>
    simp only [Kernel.rowOK, Cert4A.Kernel.mem_iff] at hr
    simp only [Kernel.coeff]
    rw [Kernel.sum_cond (List.mem_toFinset.mpr hr)]
    have := (hlam _ (natCast_mem_of_mem_labels hr)).1
    simp only [Kernel.rhs]
    push_cast
    linarith
  | pure =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Nat.ble_eq, Cert4A.Kernel.mem_iff] at hr
    obtain ⟨⟨⟨hrQ, h2⟩, he⟩, hc⟩ := hr
    have hc' := natCast_mem_of_mem_labels hc
    rw [Cert4A.Kernel.natCast_reflect, hb, Nat.mul_eq, Nat.cast_mul] at hc'
    have hp := hpure _ (natCast_mem_of_mem_labels hrQ) h (by omega) he hc'
    simp only [Kernel.coeff]
    rw [Kernel.sum_cond (List.mem_toFinset.mpr hrQ)]
    simp only [Kernel.rhs, Nat.mul_eq, Nat.sub_eq]
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  | mixed =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Nat.ble_eq, Cert4A.Kernel.mem_iff,
      Bool.not_eq_true', Nat.add_eq] at hr
    obtain ⟨⟨⟨⟨⟨⟨hrQ, htQ⟩, hrt⟩, h1⟩, k1⟩, hhk⟩, hc⟩ := hr
    have hc' := natCast_mem_of_mem_labels hc
    rw [Cert4A.Kernel.natCast_reflect, hb] at hc'
    simp only [Nat.mul_eq] at hc'
    push_cast at hc'
    have hrt' : (r : ZMod e) ≠ (t : ZMod e) := fun h' => Nat.ne_of_beq_eq_false hrt (by
      have := congrArg ZMod.val h'
      rwa [ZMod.val_cast_of_lt (lt_of_mem_labels hrQ),
        ZMod.val_cast_of_lt (lt_of_mem_labels htQ)] at this)
    have hp := hmixed _ (natCast_mem_of_mem_labels hrQ) _ (natCast_mem_of_mem_labels htQ) hrt'
      h k h1 k1 hhk (by rw [sub_sub]; exact hc')
    simp only [Kernel.coeff, Nat.add_eq, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    rw [Kernel.sum_cond (List.mem_toFinset.mpr hrQ), Kernel.sum_cond (List.mem_toFinset.mpr htQ)]
    simp only [Kernel.rhs, Nat.mul_eq, Nat.add_eq, Nat.sub_eq]
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith

/-- A branch certificate that passes `branchOK` bounds the objective of its branch by
`μ = 3/55`. -/
theorem branchOK_sound {bn : ℕ} {b : ZMod e} (hb : (bn : ZMod e) = b) {C Q : Finset (ZMod e)}
    {br : Branch} (hbr : branchOK e bn (labels C) br = true) (hlabels : br.labels = labels Q)
    {lam : ZMod e → ℚ} (hlam : ∀ r ∈ Q, 1099 / 20000 ≤ lam r ∧ lam r ≤ 67 / 220)
    (hpure : ∀ r ∈ Q, ∀ h : ℕ, 1 ≤ h → h ≤ e → b - h * r ∈ C → 1 / 2 + 1099 / 20000 ≤ h * lam r)
    (hmixed : ∀ r ∈ Q, ∀ t ∈ Q, r ≠ t → ∀ h k : ℕ, 1 ≤ h → 1 ≤ k → h + k ≤ 9 →
      b - h * r - k * t ∈ C → 1 / 2 + 1099 / 20000 ≤ h * lam r + k * lam t) :
    (67 / 220 - 1099 / 20000 + ∑ r ∈ Q, (67 / 220 - lam r)) / e ≤ 3 / 55 := by
  classical
  simp only [branchOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true] at hbr
  obtain ⟨⟨⟨hscale, hrows⟩, hloads⟩, hcost⟩ := hbr
  rw [hlabels] at hrows hloads
  -- The objective is the total width of the labels of `Π`.
  have hobj : ∑ r ∈ Q, (67 / 220 - lam r) =
      ∑ x ∈ (labels Q).toFinset, (67 / 220 - lam (x : ZMod e)) := by
    rw [toFinset_labels, Finset.sum_image fun x _ y _ h => ZMod.val_injective e h]
    simp only [ZMod.natCast_zmod_val]
  have hscale' : (0 : ℚ) < br.scale := by exact_mod_cast hscale
  have hdual : ∑ x ∈ (labels Q).toFinset, (67 / 220 - lam (x : ZMod e)) ≤ (br.rows.map fun r =>
      ((r.weight : ℚ) / br.scale) * ((Kernel.rhs r : ℚ) / 220000)).sum :=
    sum_le_of_dual_finset br.rows (labels Q).toFinset (fun r => (r.weight : ℚ) / br.scale)
      (fun r x => (Kernel.coeff r x : ℚ)) (fun r => (Kernel.rhs r : ℚ) / 220000)
      (fun x => 67 / 220 - lam (x : ZMod e))
      (fun x hx => by
        have := (hlam _ (natCast_mem_of_mem_labels (List.mem_toFinset.mp hx))).2
        linarith)
      (fun r _ => by positivity)
      (fun r hr => row_sound hb hlam hpure hmixed (hrows r hr)) fun x hx => by
        rw [Kernel.load_div, le_div_iff₀ hscale', one_mul]
        exact_mod_cast hloads x (List.mem_toFinset.mp hx)
  rw [Kernel.cost_div] at hdual
  have hcost' : (67000 : ℚ) * br.scale + Kernel.cost br.rows ≤
      12000 * (e * br.scale) + 12089 * br.scale := by
    exact_mod_cast hcost
  have he : (0 : ℚ) < e := by exact_mod_cast Nat.pos_of_neZero e
  rw [hobj, div_le_iff₀ he]
  rw [le_div_iff₀ (by positivity)] at hdual
  nlinarith

/-- Blocks that list the cores of `Cert4A.Kernel.cores` and pass `blockOK` bound the objective of
every branch of the index by `μ = 3/55`. -/
theorem bound_of_blocks {bn : ℕ} {b : ZMod e} (hb : (bn : ZMod e) = b) {blocks : List Block}
    (hcores : blocks.map Block.core = Cert4A.Kernel.cores e bn)
    (hok : blocks.all (blockOK e bn) = true) {C Q : Finset (ZMod e)} {lam : ZMod e → ℚ}
    (h0 : (0 : ZMod e) ∈ C) (hcard : 2 * C.card + 1 = e)
    (hC : Disjoint C (C.image fun c => b - c)) (hQ : Disjoint Q (C.image fun c => b - c))
    (h0Q : (0 : ZMod e) ∉ Q) (hlam : ∀ r ∈ Q, 1099 / 20000 ≤ lam r ∧ lam r ≤ 67 / 220)
    (hpure : ∀ r ∈ Q, ∀ h : ℕ, 1 ≤ h → h ≤ e → b - h * r ∈ C → 1 / 2 + 1099 / 20000 ≤ h * lam r)
    (hmixed : ∀ r ∈ Q, ∀ t ∈ Q, r ≠ t → ∀ h k : ℕ, 1 ≤ h → 1 ≤ k → h + k ≤ 9 →
      b - h * r - k * t ∈ C → 1 / 2 + 1099 / 20000 ≤ h * lam r + k * lam t) :
    (67 / 220 - 1099 / 20000 + ∑ r ∈ Q, (67 / 220 - lam r)) / e ≤ 3 / 55 := by
  subst hb
  have hcore : labels C ∈ blocks.map Block.core := hcores ▸ labels_mem_cores h0 hcard hC
  obtain ⟨blk, hblk, hcore⟩ := List.mem_map.mp hcore
  have hblk' := List.all_eq_true.mp hok blk hblk
  simp only [blockOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hblk'
  obtain ⟨hlist, hbranches⟩ := hblk'
  rw [hcore] at hlist hbranches
  have hmem : labels Q ∈ blk.branches.map Branch.labels := hlist ▸ labels_mem_allowed hQ h0Q
  obtain ⟨br, hbr, hlabels⟩ := List.mem_map.mp hmem
  exact branchOK_sound rfl (hbranches br hbr) hlabels hlam hpure hmixed

end Erdos361.Certificates.Row3Direct
