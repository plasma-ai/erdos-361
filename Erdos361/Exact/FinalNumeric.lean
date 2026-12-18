module

public import Erdos361.Certificates.Row24Signed.Sound
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict affine bounds on the lower packing cells

A positive constant residual suffices for strictness. When the original
certificate has no constant to spare, bound the requested form below by
a positive multiple of the distance to four ninths.
-/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

structure NumericRegion (x : Point) : Prop where
  hs : 61 / 140 ≤ x.s
  hu : x.s < 4 / 9
  hsli : (4 * x.s - 1) / 8 ≤ x.a
  hb : x.a ≤ (24 * x.s - 7) / 33
  ht : x.a ≤ 27 / 250
  ha : (18 - 24 * x.s) / 77 ≤ x.a

def numericGap : Form := ⟨0, -1, 0, 0, 4 / 9⟩

def numericBox : List Form :=
  [⟨0, 1, 0, 0, -61 / 140⟩, numericGap, ⟨1, -1 / 2, 0, 0, 1 / 8⟩,
    ⟨-1, 24 / 33, 0, 0, -7 / 33⟩, ⟨-1, 0, 0, 0, 27 / 250⟩,
    ⟨1, 24 / 77, 0, 0, -18 / 77⟩]

abbrev NumericWitness := ℚ × Witness

def numericStrict (cs : List Form) (f : Form) (v : NumericWitness) : Bool :=
  decide (0 < v.1) && witnessOK (cs ++ numericBox) (f.sub (numericGap.smul v.1)) v.2

/-- A zero multiplier requests the original residual test. -/
def numericOK (cs : List Form) (f : Form) (ws : Witness) (v : NumericWitness) : Bool :=
  if v.1 = 0 then decide (0 < (residual cs f ws).c₀) else numericStrict cs f v

variable {x : Point} {cs : List Form} {f : Form} {ws : Witness} {v : NumericWitness}

private theorem numericBox_sound (hx : NumericRegion x) : ∀ g ∈ numericBox, 0 ≤ g.val x := by
  intro g hg
  simp only [numericBox, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [numericGap, Form.val] <;> linarith [hx.hs, hx.hu, hx.hsli, hx.hb, hx.ht, hx.ha]

theorem numericStrict_sound (hx : NumericRegion x) (hcs : ∀ g ∈ cs, 0 ≤ g.val x)
    (hok : numericStrict cs f v = true) : 0 < f.val x := by
  simp only [numericStrict, Bool.and_eq_true, decide_eq_true_eq] at hok
  have h := witness_sound (x := x) hok.2 (by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hcs g hg
    · exact numericBox_sound hx g hg)
  have hv : 0 < (v.1 : ℝ) := by exact_mod_cast hok.1
  have hgap : 0 < numericGap.val x := by norm_num [numericGap, Form.val]; linarith [hx.hu]
  rw [Form.val_sub, Form.val_smul] at h
  exact (mul_pos hv hgap).trans_le (sub_nonneg.mp h)

private theorem positive_residual (hcs : ∀ g ∈ cs, 0 ≤ g.val x)
    (h : witnessOK cs f ws = true) (hc : 0 < (residual cs f ws).c₀) : 0 < f.val x := by
  simp only [witnessOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, decide_eq_true_eq] at h
  obtain ⟨hw, ha, hs, hp, hspan, _⟩ := h
  have hr : 0 < (residual cs f ws).val x := by
    simp only [Form.val, ha, hs, hp, hspan, Rat.cast_zero, zero_mul, zero_add]
    exact_mod_cast hc
  have hsum : 0 ≤ (ws.map fun v => (v.2 : ℝ) * (cs.getD v.1 (.const 0)).val x).sum := by
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hi, hq⟩ := hw v hv
    refine mul_nonneg (by exact_mod_cast hq) (hcs _ ?_)
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  simp only [residual, Form.val_sub, Form.val_sum, List.map_map, Function.comp_def, Form.val_smul]
    at hr
  exact hsum.trans_lt (sub_pos.mp hr)

theorem numeric_sound (hx : NumericRegion x) (hcs : ∀ g ∈ cs, 0 ≤ g.val x)
    (hws : witnessOK cs f ws = true) (hok : numericOK cs f ws v = true) : 0 < f.val x := by
  unfold numericOK at hok
  split at hok
  · exact positive_residual hcs hws (of_decide_eq_true hok)
  · exact numericStrict_sound hx hcs hok

end Erdos361.Certificates.Row24Signed
