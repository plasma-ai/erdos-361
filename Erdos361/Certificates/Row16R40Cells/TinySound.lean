module

public import Erdos361.Certificates.Row16R40Cells.TinyDonorSound
public import Erdos361.UpperBound.Rows.Row16.R40TinyRates
import Erdos361.Certificates.Row16R40Cells.TinyLossSound
import Erdos361.UpperBound.Rows.Row16.R40Tiny
import Erdos361.UpperBound.Rows.Row16.R40TinyChord
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A checked tiny strip satisfies the real donor and shift requirements -/

@[expose] public section

namespace Erdos361.Certificates.Row16R40Cells

open Row15Cells (Affine)
open Row16R40Envelope (prefixRecords)
open Row16R40Triples (blocks knots)
open Erdos361.Row16 (r40TinyLoss r40TinyKnot r40TinyChord R40DonorGates)

private theorem tiny_checkedLE {p q : NQ} (h : p.le q = true) : (p.val : ℝ) ≤ q.val :=
  Rat.cast_le.mpr ((NQ.le_iff _ _).mp h)

private theorem tiny_checkedLT {p q : NQ} (h : p.lt q = true) : (p.val : ℝ) < q.val :=
  Rat.cast_lt.mpr ((NQ.lt_iff _ _).mp h)

private theorem tiny_equal_sound {p q : NQ} (h : equalQ p q = true) : (p.val : ℝ) = q.val := by
  obtain ⟨h₀, h₁⟩ := Bool.and_eq_true_iff.mp h
  exact le_antisymm (tiny_checkedLE h₀) (tiny_checkedLE h₁)

private theorem tinyChain_sound {start finish : NQ} {cs : List TinyPiece} {w : ℝ}
    (hc : tinyChain start finish cs = true) (hstart : (start.val : ℝ) ≤ w) (hfinish : w ≤ finish.val)
    (hne : cs ≠ []) : ∃ c ∈ cs, (c.lo.val : ℝ) ≤ w ∧ w ≤ c.hi.val := by
  induction cs generalizing start with
  | nil => exact (hne rfl).elim
  | cons c cs ih =>
    obtain ⟨hleft, hrest⟩ := Bool.and_eq_true_iff.mp hc
    have hleft' := tiny_equal_sound hleft
    by_cases h : w ≤ (c.hi.val : ℝ)
    · exact ⟨c, by simp, by rwa [← hleft'], h⟩
    · by_cases hn : cs = []
      · rw [hn, tinyChain] at hrest
        exact (h (hfinish.trans_eq (tiny_equal_sound hrest).symm)).elim
      · obtain ⟨d, hd, h₀, h₁⟩ := ih hrest (le_of_not_ge h) hn
        exact ⟨d, List.mem_cons_of_mem _ hd, h₀, h₁⟩

private theorem tinyChord_value {U : NQ} {piece : TinyPiece} {w : ℝ}
    (hp : piece.lo.lt piece.hi = true) (hm : (tinyLossQ U piece.lo).le (tinyLossQ U piece.hi) = true)
    (hl : (tinyDropQ piece.lo).le ((Row16R40Rates.rate 4).mul piece.lo) = true)
    (hu : (tinyDropQ piece.hi).le ((Row16R40Rates.rate 4).mul piece.hi) = true) :
    (tinyChordForm U piece).val w = r40TinyChord piece.lo.val piece.hi.val w
      (r40TinyLoss U.val piece.lo.val) (r40TinyLoss U.val piece.hi.val) := by
  simp only [tinyChordForm, Affine.val_add, Affine.val_constant, Affine.val_mul, Affine.val_sub,
    Affine.val_arg, NQ.val_div, NQ.val_tsub, Rat.cast_div, Rat.cast_max, Rat.cast_sub, Rat.cast_zero]
  rw [max_eq_left (sub_nonneg.mpr (tiny_checkedLE hm)), max_eq_left (sub_nonneg.mpr (tiny_checkedLT hp).le),
    tinyLossQ_val hl, tinyLossQ_val hu]
  unfold r40TinyChord
  ring

private theorem tinyQuarter_val : ((NQ.ofFrac 1 4).val : ℝ) = 1 / 4 := by
  norm_num [NQ.val, NQ.ofFrac, NQ.den]

private theorem tinyRight_value (w : ℝ) : tinyRightForm.val w = 1 / 4 - w := by
  simp only [tinyRightForm, Affine.val_sub, Affine.val_arg, Affine.val_constant, tinyQuarter_val]

private theorem tinyMass_value {L U : NQ} {c : TinyCell} {piece : TinyPiece} {w : ℝ}
    (hL : (1 / 4 : ℝ) ≤ L.val) (hU : (1 / 4 : ℝ) ≤ U.val) :
    (tinyMassForm L U c piece).val w = ramp L.val - c.prefixCost.val -
      (10 / 29) * (U.val - 1 / 4 + 1 / 1000) - (tinyChordForm U piece).val w := by
  have h₃ : ((Row16R40Rates.rate 3).val : ℝ) = 10 / 29 := Erdos361.Row16.r40_pureRate_three
  simp only [tinyMassForm, Affine.val_sub, Affine.val_constant, val_rampQ hL, NQ.val_mul, NQ.val_add,
    NQ.val_tsub, Rat.cast_mul, Rat.cast_add, Rat.cast_max, Rat.cast_sub, Rat.cast_zero,
    tinyQuarter_val, tinyScale_val, h₃, max_eq_left (sub_nonneg.mpr hU)]

private theorem tiny_piece_exact_gates {L U : NQ} {c : TinyCell} {piece : TinyPiece} {w : ℝ}
    (hc : tinyPieceOK L U c piece = true) (hlen : c.donor.length = types.length)
    (hL : (1 / 4 : ℝ) ≤ L.val) (hU : (1 / 4 : ℝ) ≤ U.val)
    (hlo : (piece.lo.val : ℝ) ≤ w) (hhi : w ≤ piece.hi.val) :
    R40DonorGates false (1 / 1000) c.p.val (1 / 4 - w)
      (ramp L.val - c.prefixCost.val - (10 / 29) * (U.val - 1 / 4 + 1 / 1000) - r40TinyLoss U.val w) := by
  have hg := tiny_piece_donor hc hlen hlo hhi
  rw [tinyRight_value, tinyMass_value hL hU] at hg
  simp only [tinyPieceOK, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hcut, hmono⟩, hdl⟩, hdu⟩, hknots⟩, _⟩, _⟩, _⟩ := hc
  have hNo : ∀ h ∈ Finset.Icc 5 15, ¬ ((piece.lo.val : ℝ) < r40TinyKnot h ∧ r40TinyKnot h < piece.hi.val) := by
    intro h hh hf
    have hh' := Finset.mem_Icc.mp hh
    have hi : h ∈ tinyIndices := by
      rw [tinyIndices, List.mem_range'_1]
      omega
    have hcheck := List.all_eq_true.mp hknots h hi
    have hl : piece.lo.lt (tinyKnotQ h) = true := (NQ.lt_iff _ _).mpr
      (by exact_mod_cast (tinyKnotQ_val hh ▸ hf.1))
    have hr : (tinyKnotQ h).lt piece.hi = true := (NQ.lt_iff _ _).mpr
      (by exact_mod_cast (tinyKnotQ_val hh ▸ hf.2))
    simp [hl, hr] at hcheck
  have hChord := Erdos361.Row16.r40TinyLoss_le_chord (U := (U.val : ℝ)) (tiny_checkedLT hcut) hlo hhi hNo
  rw [tinyChord_value hcut hmono hdl hdu] at hg
  exact Erdos361.Row16.r40DonorGates_mono_mass (by linarith only [hChord]) hg

private theorem tiny_prefix_recorded {U : NQ} {c : TinyCell} (hp : tinyPrefixRecordedQ U c = true) :
    (U, c.p, c.prefixCost) ∈ prefixRecords := by
  obtain ⟨⟨e, p, z⟩, hm, hq⟩ := List.any_eq_true.mp hp
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := by simpa only [Bool.and_eq_true] using hq
  have he : e = U := literalEq_sound h₁
  have hpc : p = c.p := literalEq_sound h₂
  have hzc : z = c.prefixCost := literalEq_sound h₃
  simpa only [he, hpc, hzc] using hm

/-- The exact physical requirements from one checked tiny-period certificate. -/
structure TinyBounds (L U : NQ) (c : TinyCell) : Prop where
  /-- The positive prefix is in the shared admitted-prefix table. -/
  acceptedPrefix : (U, c.p, c.prefixCost) ∈ prefixRecords
  /-- The shift can be chosen strictly positive. -/
  shift_pos : (0 : ℝ) < c.w₀.val
  /-- The shift interval is ordered. -/
  shift_order : (c.w₀.val : ℝ) ≤ c.w₁.val
  /-- The tiny trim does not go beyond the quarter. -/
  shift_upper : (c.w₁.val : ℝ) < 1 / 4
  /-- The shift intervals start with a positive integer. -/
  period_pos : 0 < ⌊(c.w₁.val : ℝ) / (1 / 1000 : ℝ)⌋₊
  /-- Consecutive whole-period shifts overlap through the largest tiny period. -/
  shift_overlap : let j := ⌊(c.w₁.val : ℝ) / (1 / 1000 : ℝ)⌋₊
    ((j : ℝ) + 1) * c.w₀.val ≤ (j : ℝ) * c.w₁.val
  /-- The donor gates hold at all shifts in the checked strip. -/
  gates : ∀ w : ℝ, (c.w₀.val : ℝ) ≤ w → w ≤ c.w₁.val →
    R40DonorGates false (1 / 1000) c.p.val (1 / 4 - w)
      (ramp L.val - c.prefixCost.val - (10 / 29) * (U.val - 1 / 4 + 1 / 1000) - r40TinyLoss U.val w)

/-- Soundness of the complete tiny-period witness for one cutoff block. -/
theorem tiny_sound {L U : NQ} {c : TinyCell} (hc : tinyOK L U c = true) (hne : c.pieces ≠ [])
    (hL : (1 / 4 : ℝ) ≤ L.val) (hU : (1 / 4 : ℝ) ≤ U.val) : TinyBounds L U c := by
  simp only [tinyOK, Bool.and_eq_true, Nat.blt_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hpos⟩, horder⟩, hup⟩, hj⟩, hprefix⟩, _⟩, hover⟩, hlen⟩, hchain⟩, hpieces⟩ := hc
  have hj₀ : (c.w₁.div tinyScale).floorNat = ⌊(c.w₁.val : ℝ) / (1 / 1000 : ℝ)⌋₊ := by
    rw [NQ.floorNat_eq, ← Int.floor_toNat, ← Int.floor_toNat]
    have h := congrArg Int.toNat ((Rat.floor_cast (α := ℝ) ((c.w₁.div tinyScale).val)).symm)
    simpa only [NQ.val_div, Rat.cast_div, tinyScale_val] using h
  refine ⟨tiny_prefix_recorded hprefix, ?_, (tiny_checkedLT horder).le, ?_, hj₀ ▸ hj, ?_, ?_⟩
  · simpa only [NQ.val_ofNat, Nat.cast_zero, Rat.cast_zero] using tiny_checkedLT hpos
  · simpa only [tinyQuarter_val] using tiny_checkedLT hup
  · have h := tiny_checkedLE hover
    simp only [NQ.val_nsmul, Rat.cast_mul] at h
    push_cast at h
    rw [hj₀] at h
    exact h
  · intro w hw₀ hw₁
    obtain ⟨piece, hp, hl, hu⟩ := tinyChain_sound hchain hw₀ hw₁ hne
    exact tiny_piece_exact_gates (List.all_eq_true.mp hpieces _ hp) (Nat.eq_of_beq_eq_true hlen) hL hU hl hu

/-- A checked tiny block together with the information needed by the physical profile. -/
structure TinySelection (s : ℝ) where
  /-- The left cutoff endpoint. -/
  lower : NQ
  /-- The right cutoff endpoint. -/
  upper : NQ
  /-- The tiny witness. -/
  cell : TinyCell
  /-- The cutoff lies above the block's left endpoint. -/
  cutoffLower : (lower.val : ℝ) ≤ s
  /-- The cutoff lies below the block's right endpoint. -/
  cutoffUpper : s ≤ (upper.val : ℝ)
  /-- The upper block endpoint stays in the R40 band. -/
  upperBound : (upper.val : ℝ) ≤ 8 / 29
  /-- The block is in the shared triple-exception grid. -/
  block : (lower, upper) ∈ blocks knots
  /-- The checked physical bounds. -/
  bounds : TinyBounds lower upper cell

/-- The checked witness gives the tiny selection on its cutoff block. -/
theorem select_tiny {L U : NQ} {c : TinyCell} {s : ℝ} (hc : tinyOK L U c = true)
    (hb : blockRecordedQ L U = true) (hne : c.pieces ≠ []) (hL : (1 / 4 : ℝ) ≤ L.val)
    (hU : (1 / 4 : ℝ) ≤ U.val) (hlo : (L.val : ℝ) ≤ s) (hhi : s ≤ U.val)
    (hu : (U.val : ℝ) ≤ 8 / 29) : Nonempty (TinySelection s) :=
  ⟨⟨L, U, c, hlo, hhi, hu, blockRecordedQ_sound hb, tiny_sound hc hne hL hU⟩⟩

end Erdos361.Certificates.Row16R40Cells
