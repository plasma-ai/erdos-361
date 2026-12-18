module

public import Erdos361.Certificates.Row16R40Cells.Checker
public import Erdos361.UpperBound.Rows.Row16.R40DonorGates
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The affine R40 donor certificates imply the translated Lev gates -/

@[expose] public section

namespace Erdos361.Certificates.Row16R40Cells

open Row15Cells (Affine)
open Erdos361.Row16 (r40Left r40Right r40WidthLong r40WidthParameter r40WidthSpan R40DonorGate R40DonorGates)

private theorem after_sound {lo hi : NQ} {a : ℝ} {v b z : Affine} {d k h : ℕ} (hh : 2 * k ≤ h)
    (hlo : (lo.val : ℝ) ≤ a) (hhi : a ≤ hi.val) :
    ∀ {mode}, afterOK v b z lo hi d k h mode = true →
      1 < r40Right (v.val a) (z.val a) d k h ∨
      (4 * k ≤ h ∧ (d : ℝ) * a < r40WidthLong (z.val a) d k h) ∨
      (h < 4 * k ∧ ((d : ℝ) * a < r40WidthParameter (z.val a) d k h ∨
        (d : ℝ) * a < r40WidthSpan (v.val a) (b.val a) (z.val a) d k h))
  | 0, hp => by
    left
    unfold afterOK at hp
    have hk : k ≤ h := by omega
    have H := Affine.checkLT_sound hp hlo hhi
    simp only [Affine.val_sub, Affine.val_add, Affine.val_constant, Affine.val_nsmul, NQ.val_ofNat,
      Rat.cast_natCast, Nat.mul_eq, Nat.succ_eq_add_one, Nat.sub_eq] at H
    push_cast [Nat.cast_sub hk] at H
    unfold r40Right
    linarith only [H]
  | 1, hp => by
    right
    left
    obtain ⟨hLong, hp⟩ := Bool.and_eq_true_iff.mp hp
    refine ⟨Nat.ble_eq.mp hLong, ?_⟩
    have H := Affine.checkLT_sound hp hlo hhi
    simp only [Affine.val_sub, Affine.val_nsmul, Affine.val_arg, Nat.mul_eq, Nat.sub_eq, Nat.add_eq] at H
    push_cast [Nat.cast_sub hh] at H
    unfold r40WidthLong
    linarith only [H]
  | 2, hp => by
    right
    right
    obtain ⟨hShort, hp⟩ := Bool.and_eq_true_iff.mp hp
    refine ⟨Nat.blt_eq.mp hShort, Or.inl ?_⟩
    have H := Affine.checkLT_sound hp hlo hhi
    simp only [Affine.val_sub, Affine.val_nsmul, Affine.val_arg, Nat.mul_eq, Nat.sub_eq,
      Nat.succ_eq_add_one] at H
    push_cast [Nat.cast_sub hh] at H
    unfold r40WidthParameter
    linarith only [H]
  | 3, hp => by
    right
    right
    obtain ⟨hShort, hp⟩ := Bool.and_eq_true_iff.mp hp
    have hSh : h < 4 * k := Nat.blt_eq.mp hShort
    refine ⟨hSh, Or.inr ?_⟩
    have H := Affine.checkLT_sound hp hlo hhi
    simp only [Affine.val_sub, Affine.val_nsmul, Affine.val_arg, Nat.mul_eq, Nat.sub_eq,
      Nat.succ_eq_add_one] at H
    push_cast [Nat.cast_sub hSh.le] at H
    unfold r40WidthSpan
    linarith only [H]
  | mode + 4, hp => by simp [afterOK] at hp

/-- Each checked translated Lev type supplies its strict physical alternative. -/
theorem typeOK_sound {retain : Bool} {lo hi : NQ} {a : ℝ} {v b z : Affine} {d k h mode : ℕ}
    (hp : typeOK retain v b z lo hi (d, k) (h, mode) = true)
    (hlo : (lo.val : ℝ) ≤ a) (hhi : a ≤ hi.val) : R40DonorGate retain a (v.val a) (b.val a) (z.val a) d k := by
  change (if Nat.beq h 0 then Nat.beq mode 0 && ((z.nsmul (Nat.mul d k)).sub (b.sub v)).checkLT lo hi
    else Nat.ble (Nat.mul 2 k) h && Nat.beq (Nat.mod h d) 0 &&
      (leftGate retain v b z d k h).checkLT lo hi && afterOK v b z lo hi d k h mode) = true at hp
  split at hp
  · left
    have H := Affine.checkLT_sound (Bool.and_eq_true_iff.mp hp).2 hlo hhi
    simp only [Affine.val_sub, Affine.val_nsmul, Nat.mul_eq, Nat.cast_mul] at H
    linarith only [H]
  · right
    simp only [Bool.and_eq_true, Nat.ble_eq] at hp
    obtain ⟨⟨⟨hh, hdiv⟩, hl⟩, hr⟩ := hp
    simp only [Nat.mul_eq] at hh
    refine ⟨h, hh, Nat.dvd_iff_mod_eq_zero.mpr (Nat.eq_of_beq_eq_true hdiv), ?_, after_sound hh hlo hhi hr⟩
    have H := Affine.checkLT_sound hl hlo hhi
    have hk : k ≤ h := by omega
    cases hret : retain
    · simp only [leftGate, hret, Bool.false_eq_true, ite_false, Affine.val_sub, Affine.val_add,
        Affine.val_constant, Affine.val_nsmul, NQ.val_ofNat, Rat.cast_natCast, Nat.mul_eq,
        Nat.sub_eq, Nat.succ_eq_add_one] at H
      push_cast [Nat.cast_sub hk] at H
      simp only [r40Left, Bool.false_eq_true, ite_false]
      linarith only [H]
    · simp only [leftGate, hret, ite_true, Affine.val_sub, Affine.val_add, Affine.val_constant,
        Affine.val_nsmul, NQ.val_ofNat, Rat.cast_natCast, Nat.mul_eq, Nat.sub_eq, Nat.succ_eq_add_one] at H
      push_cast [Nat.cast_sub hh] at H
      simp only [r40Left, ite_true]
      linarith only [H]

private theorem mem_types {d k : ℕ} (hd : 0 < d) (hk : 0 < k) (hdk : d * k ≤ 5) : (d, k) ∈ types := by
  have hd₁ := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hk₁ := (Nat.le_mul_of_pos_left k hd).trans hdk
  interval_cases d <;> interval_cases k <;> first | decide | omega

set_option maxHeartbeats 600000 in
/-- The cell's donor certificate holds at every minimum between the endpoints. -/
theorem donorOK_sound {lower : NQ} {c : Cell} {a : ℝ} (hc : donorOK lower c = true)
    (hlo : (c.lo.val : ℝ) ≤ a) (hhi : a ≤ c.hi.val) :
    R40DonorGates c.retain a (c.leftForm.val a) (c.rightForm.val a) ((c.massForm lower).val a) := by
  simp only [donorOK, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hlen, hmass⟩, hspan⟩, htypes⟩ := hc
  refine ⟨Affine.checkLT_sound hmass hlo hhi, ?_, ?_⟩
  · have H := Affine.checkLT_sound hspan hlo hhi
    simp only [Affine.val_sub, Affine.val_nsmul, Nat.cast_ofNat] at H
    linarith only [H]
  · intro d k hd hk hdk
    have hm := mem_types hd hk hdk
    have hlen' := Nat.eq_of_beq_eq_true hlen
    have hzip := List.map_fst_zip (l₁ := types) (l₂ := c.donor) hlen'.ge
    rw [← hzip] at hm
    obtain ⟨⟨dk, h, mode⟩, hm, heq⟩ := List.mem_map.mp hm
    change dk = (d, k) at heq
    subst dk
    have hw : typeOK c.retain c.leftForm c.rightForm (c.massForm lower) c.lo c.hi (d, k) (h, mode) = true :=
      List.all_eq_true.mp htypes ((d, k), (h, mode)) hm
    exact typeOK_sound hw hlo hhi

end Erdos361.Certificates.Row16R40Cells
