module

public import Erdos361.Certificates.T7Windows.Rows
import Erdos361.Certificates.T7Windows.CellsS1
import Erdos361.Certificates.T7Windows.CellsS2
import Erdos361.Certificates.T7Windows.CellsS3
import Erdos361.Certificates.T7Windows.CellsS4
import all Erdos361.Certificates.T7Windows.Sound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Equality in the small window cells at 23/60

The dual costs are strict at both ends of each cell except at 19/480.
Every endpoint with positive interpolation weight must attain the bound.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates Certificates.T7Windows Certificates.T7Windows.Kernel

private def tinyEnd (c : Cell) (t : NQ) : Bool :=
  NQ.lt (value c t c.rows) bound || (Nat.beq t.num 19 && Nat.beq t.denPred 479)

private def tinyCell (c : Cell) : Bool := tinyEnd c c.lo && tinyEnd c c.hi

private theorem tiny_end {c : Cell} {t : NQ} (ht : tinyEnd c t = true) :
    ((value c t c.rows).val : ℝ) < 1 / 12 ∨ (t.val : ℝ) = 19 / 480 := by
  simp only [tinyEnd, Bool.or_eq_true, Bool.and_eq_true] at ht
  rcases ht with ht | ⟨hn, hd⟩
  · left
    have h := lt_real ht
    rwa [show (bound.val : ℝ) = 1 / 12 by norm_num [bound, NQ.val, NQ.den]] at h
  · right
    norm_num [NQ.val, NQ.den, Nat.eq_of_beq_eq_true hn, Nat.eq_of_beq_eq_true hd]

/-- A checked dual can attain the bound only at the exceptional scale. -/
private theorem tiny_cell {c : Cell} (hc : cellOK c = true) (ht : tinyCell c = true)
    {a : ℝ} (hlo : (c.lo.val : ℝ) ≤ a) (hhi : a ≤ c.hi.val)
    {m : ℕ → ℝ} (hm : Admissible c a (1 / 12) m) : a = 19 / 480 := by
  obtain ⟨hm, hrows, hx⟩ := hm
  simp only [cellOK, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨-, hrowsok⟩, hloads⟩, hv₀⟩, hv₁⟩ := hc
  obtain ⟨θ, hθ₀, hθ₁, ha⟩ := exists_mix hlo hhi
  have hb : ((bound.val : ℚ) : ℝ) = 1 / 12 := by norm_num [bound, NQ.val, NQ.den]
  have e₀ := le_real hv₀
  have e₁ := le_real hv₁
  rw [hb] at e₀ e₁
  have hrs := rows_sound hθ₀ hθ₁ ha hlo hrows c.rows fun r h =>
    ⟨(hrowsok r h).1.1, (hrowsok r h).1.2, (hrowsok r h).2⟩
  rw [← sum_objective] at hx
  have hsum : 1 / 12 ≤ θ * (value c c.lo c.rows).val + (1 - θ) * (value c c.hi c.rows).val := by
    refine hx.trans ((Finset.sum_le_sum fun t ht => ?_).trans hrs)
    refine mul_le_mul_of_nonneg_right ?_ (hm t)
    have h := le_real (hloads t (List.mem_range.mpr (Finset.mem_range.mp ht)))
    rw [NQ.val_add] at h
    push_cast at h
    linarith
  simp only [tinyCell, Bool.and_eq_true] at ht
  obtain ⟨hl, hr⟩ := ht
  have hl' : θ * c.lo.val = θ * (19 / 480) := by
    rcases tiny_end hl with hl | hl
    · have hθ : θ = 0 := by
        by_contra! h
        linarith only [hsum, mul_lt_mul_of_pos_left hl (lt_of_le_of_ne hθ₀ (Ne.symm h)),
          mul_le_mul_of_nonneg_left e₁ (sub_nonneg.mpr hθ₁)]
      rw [hθ, zero_mul, zero_mul]
    · rw [hl]
  have hr' : (1 - θ) * c.hi.val = (1 - θ) * (19 / 480) := by
    rcases tiny_end hr with hr | hr
    · have hθ : 1 - θ = 0 := by
        by_contra! h
        linarith only [hsum, mul_le_mul_of_nonneg_left e₀ hθ₀,
          mul_lt_mul_of_pos_left hr (lt_of_le_of_ne (sub_nonneg.mpr hθ₁) (Ne.symm h))]
      rw [hθ, zero_mul, zero_mul]
    · rw [hr]
  linarith only [hl', hr', ha]

private theorem tiny_chain {start finish : NQ} {cs : List Cell}
    (hc : chainOK start finish cs = true) (ht : cs.all tinyCell = true)
    (hne : cs ≠ []) {a : ℝ} (hl : (start.val : ℝ) ≤ a) (hr : a ≤ finish.val)
    (hm : ∀ c : Cell, ∃ m, Admissible c a (1 / 12) m) : a = 19 / 480 := by
  obtain ⟨c, hmem, hok, hlo, hhi⟩ := chain_sound hc hne hl hr
  obtain ⟨m, hm⟩ := hm c
  exact tiny_cell hok (List.all_eq_true.mp ht c hmem) hlo hhi hm

/-- The four chains leave just the common endpoint of two cells. -/
theorem eighth_join_tiny_cells {a : ℝ} (ha₀ : 1 / 400 ≤ a) (ha₁ : a ≤ 1 / 24)
    (hm : ∀ c : Cell, ∃ m, Admissible c a (1 / 12) m) : a = 19 / 480 := by
  rcases le_total a (1 / 200) with h₁ | h₁
  · exact tiny_chain cells_s1_ok (by decide +kernel) (by unfold cells_s1; exact List.cons_ne_nil _ _)
      (by norm_num [NQ.val, NQ.den]; linarith) (by norm_num [NQ.val, NQ.den]; linarith) hm
  rcases le_total a (1 / 100) with h₂ | h₂
  · exact tiny_chain cells_s2_ok (by decide +kernel) (by unfold cells_s2; exact List.cons_ne_nil _ _)
      (by norm_num [NQ.val, NQ.den]; linarith) (by norm_num [NQ.val, NQ.den]; linarith) hm
  rcases le_total a (1 / 40) with h₃ | h₃
  · exact tiny_chain cells_s3_ok (by decide +kernel) (by unfold cells_s3; exact List.cons_ne_nil _ _)
      (by norm_num [NQ.val, NQ.den]; linarith) (by norm_num [NQ.val, NQ.den]; linarith) hm
  · exact tiny_chain cells_s4_ok (by decide +kernel) (by unfold cells_s4; exact List.cons_ne_nil _ _)
      (by norm_num [NQ.val, NQ.den]; linarith) (by norm_num [NQ.val, NQ.den]; linarith) hm

end Erdos361.Reciprocal
