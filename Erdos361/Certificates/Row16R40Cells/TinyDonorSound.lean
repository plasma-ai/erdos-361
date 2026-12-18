module

public import Erdos361.Certificates.Row16R40Cells.TinyChecker
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tiny R40 donor inequalities at the maximal one-thousandth period -/

@[expose] public section

namespace Erdos361.Certificates.Row16R40Cells

open Row15Cells (Affine)
open Erdos361.Row16 (r40Left r40Right r40WidthLong r40WidthParameter r40WidthSpan R40DonorGate R40DonorGates)

/-- The tiny checker uses the worst physical period throughout the strip. -/
@[simp] theorem tinyScale_val : (tinyScale.val : ℝ) = 1 / 1000 := by
  norm_num [tinyScale, NQ.val, NQ.ofFrac, NQ.den]

private theorem tiny_after_sound {lo hi : NQ} {w : ℝ} {v b z : Affine} {d k h : ℕ} (hh : 2 * k ≤ h)
    (hlo : (lo.val : ℝ) ≤ w) (hhi : w ≤ hi.val) :
    ∀ {mode}, tinyAfterOK v b z lo hi d k h mode = true →
      1 < r40Right (v.val w) (z.val w) d k h ∨
      (4 * k ≤ h ∧ (d : ℝ) * (1 / 1000) < r40WidthLong (z.val w) d k h) ∨
      (h < 4 * k ∧ ((d : ℝ) * (1 / 1000) < r40WidthParameter (z.val w) d k h ∨
        (d : ℝ) * (1 / 1000) < r40WidthSpan (v.val w) (b.val w) (z.val w) d k h))
  | 0, hp => by
    left
    change afterOK v b z lo hi d k h 0 = true at hp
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
    simp only [Affine.val_sub, Affine.val_nsmul, Affine.val_constant, tinyScale_val,
      Nat.mul_eq, Nat.sub_eq, Nat.add_eq] at H
    push_cast [Nat.cast_sub hh] at H
    unfold r40WidthLong
    linarith only [H]
  | 2, hp => by
    right
    right
    obtain ⟨hShort, hp⟩ := Bool.and_eq_true_iff.mp hp
    refine ⟨Nat.blt_eq.mp hShort, Or.inl ?_⟩
    have H := Affine.checkLT_sound hp hlo hhi
    simp only [Affine.val_sub, Affine.val_nsmul, Affine.val_constant, tinyScale_val,
      Nat.mul_eq, Nat.sub_eq, Nat.succ_eq_add_one] at H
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
    simp only [Affine.val_sub, Affine.val_nsmul, Affine.val_constant, tinyScale_val,
      Nat.mul_eq, Nat.sub_eq, Nat.succ_eq_add_one] at H
    push_cast [Nat.cast_sub hSh.le] at H
    unfold r40WidthSpan
    linarith only [H]
  | mode + 4, hp => by simp [tinyAfterOK] at hp

private theorem tiny_type_sound {lo hi : NQ} {w : ℝ} {v b z : Affine} {d k h mode : ℕ}
    (hp : tinyTypeOK v b z lo hi (d, k) (h, mode) = true)
    (hlo : (lo.val : ℝ) ≤ w) (hhi : w ≤ hi.val) :
    R40DonorGate false (1 / 1000) (v.val w) (b.val w) (z.val w) d k := by
  change (if Nat.beq h 0 then typeOK false v b z lo hi (d, k) (h, mode)
    else Nat.ble (Nat.mul 2 k) h && Nat.beq (Nat.mod h d) 0 && (leftGate false v b z d k h).checkLT lo hi &&
      tinyAfterOK v b z lo hi d k h mode) = true at hp
  split at hp
  · left
    rename_i hh₀
    have hpack : (Nat.beq mode 0 && ((z.nsmul (Nat.mul d k)).sub (b.sub v)).checkLT lo hi) = true := by
      change (if Nat.beq h 0 then Nat.beq mode 0 && ((z.nsmul (Nat.mul d k)).sub (b.sub v)).checkLT lo hi
        else _) = true at hp
      rwa [ite_eq_left hh₀] at hp
    have H := Affine.checkLT_sound (Bool.and_eq_true_iff.mp hpack).2 hlo hhi
    simp only [Affine.val_sub, Affine.val_nsmul, Nat.mul_eq, Nat.cast_mul] at H
    linarith only [H]
  · right
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq] at hp
    obtain ⟨⟨⟨hh, hdiv⟩, hl⟩, hr⟩ := hp
    refine ⟨h, hh, Nat.dvd_iff_mod_eq_zero.mpr (Nat.eq_of_beq_eq_true hdiv), ?_, tiny_after_sound hh hlo hhi hr⟩
    have H := Affine.checkLT_sound hl hlo hhi
    have hk : k ≤ h := by omega
    simp only [leftGate, Bool.false_eq_true, ite_false, Affine.val_sub, Affine.val_add,
      Affine.val_constant, Affine.val_nsmul, NQ.val_ofNat, Rat.cast_natCast, Nat.mul_eq,
      Nat.sub_eq, Nat.succ_eq_add_one] at H
    push_cast [Nat.cast_sub hk] at H
    simp only [r40Left, Bool.false_eq_true, ite_false]
    linarith only [H]

private theorem tiny_mem_types {d k : ℕ} (hd : 0 < d) (hk : 0 < k) (hdk : d * k ≤ 5) : (d, k) ∈ types := by
  have hd₁ := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hk₁ := (Nat.le_mul_of_pos_left k hd).trans hdk
  interval_cases d <;> interval_cases k <;> first | decide | omega

set_option maxHeartbeats 600000 in
/-- A checked tiny piece supplies every translated donor gate at the loss chord. -/
theorem tiny_piece_donor {L U : NQ} {c : TinyCell} {piece : TinyPiece} {w : ℝ}
    (hp : tinyPieceOK L U c piece = true) (hlen : c.donor.length = types.length)
    (hlo : (piece.lo.val : ℝ) ≤ w) (hhi : w ≤ piece.hi.val) :
    R40DonorGates false (1 / 1000) c.p.val (tinyRightForm.val w) ((tinyMassForm L U c piece).val w) := by
  simp only [tinyPieceOK, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨_, hm⟩, hs⟩, htypes⟩ := hp
  refine ⟨Affine.checkLT_sound hm hlo hhi, ?_, ?_⟩
  · have H := Affine.checkLT_sound hs hlo hhi
    simp only [Affine.val_sub, Affine.val_nsmul, Affine.val_constant, Nat.cast_ofNat] at H
    linarith only [H]
  · intro d k hd hk hdk
    have hm := tiny_mem_types hd hk hdk
    have hzip := List.map_fst_zip (l₁ := types) (l₂ := c.donor) hlen.ge
    rw [← hzip] at hm
    obtain ⟨⟨dk, h, mode⟩, hm, heq⟩ := List.mem_map.mp hm
    change dk = (d, k) at heq
    subst dk
    have hw : tinyTypeOK (Affine.constant c.p) tinyRightForm (tinyMassForm L U c piece)
      piece.lo piece.hi (d, k) (h, mode) = true := List.all_eq_true.mp htypes ((d, k), (h, mode)) hm
    simpa only [Affine.val_constant] using tiny_type_sound hw hlo hhi

end Erdos361.Certificates.Row16R40Cells
