module

public import Erdos361.Certificates.Row16G15Shifted.Data
public import Erdos361.Certificates.Row16R40Envelope.Sound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Interpreting the shifted integral checker and covering its two parameters -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Row16G15Shifted

open Row16R40Envelope (occupancy word point point_mono)

private theorem real_le {x y : NQ} (h : x.le y = true) : (x.val : ℝ) ≤ y.val := by
  exact_mod_cast (NQ.le_iff _ _).mp h

/-- Scalar conditions and heights decoded from a checked rectangle. -/
theorem Cell.bounds {C : Cell} (h : C.gate = true) :
    (C.small.val : ℝ) ≤ C.upper.val ∧
    (C.budget.val : ℝ) = 2 * C.lower.val - (4 / 5) * C.large.val ∧
    (C.early.val : ℝ) = 2 * C.budget.val - 1 ∧
    (C.small.val : ℝ) ≤ C.early.val ∧ (C.early.val : ℝ) ≤ C.upper.val ∧
    (C.upper.val : ℝ) ≤ C.budget.val ∧ (1 / 6 : ℝ) ≤ 2 * C.lower.val := by
  simp only [Cell.gate, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hsmall, hbudget⟩, hearly⟩, hD₀⟩, hD₁⟩, hB⟩, hramp⟩ := h
  have h₁ := real_le hbudget
  have h₂ := real_le hearly
  have h₃ := real_le hramp
  norm_num [NQ.val_mul, NQ.val_nsmul, NQ.val_ofFrac, NQ.val_ofNat] at h₁ h₂ h₃
  refine ⟨real_le hsmall, ?_, ?_, real_le hD₀, real_le hD₁, real_le hB, h₃⟩
  · simp only [Cell.budget, NQ.val_tsub, Rat.cast_max, Rat.cast_sub, Rat.cast_zero,
      NQ.val_nsmul, NQ.val_mul, NQ.val_ofFrac 4 (by decide : 0 < 5), Rat.cast_mul,
      Rat.cast_div, Nat.cast_ofNat]
    exact max_eq_left (sub_nonneg.mpr h₁)
  · simp only [Cell.early, NQ.val_tsub, Rat.cast_max, Rat.cast_sub, Rat.cast_zero,
      NQ.val_nsmul, NQ.val_ofNat, Rat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    norm_num
    exact h₂

/-- The checked cuts are translated and truncated at the lower minimum. -/
theorem Cell.cast_cut (C : Cell) (m i : ℕ) :
    ((C.cut m i).val : ℝ) = max 0 (((point C.upper C.budget m i).val : ℝ) - C.small.val) := by
  simp only [Cell.cut, NQ.val_tsub, Rat.cast_max, Rat.cast_sub, Rat.cast_zero, max_comm]

/-- Monotonicity of the real cuts after subtracting the lower minimum. -/
theorem Cell.cut_mono (C : Cell) (m : ℕ) : Monotone fun i => ((C.cut m i).val : ℝ) := by
  intro i j hij
  change ((C.cut m i).val : ℝ) ≤ (C.cut m j).val
  rw [Cell.cast_cut, Cell.cast_cut]
  exact max_le_max_left _ (sub_le_sub_right (point_mono C.upper C.budget m hij) _)

/-- The checked early cutoff, in the same translated coordinates. -/
theorem Cell.cast_split {C : Cell} (h : (C.small.val : ℝ) ≤ C.early.val) :
    (C.split.val : ℝ) = (C.early.val : ℝ) - C.small.val := by
  simp only [Cell.split, NQ.val_tsub, Rat.cast_max, Rat.cast_sub, Rat.cast_zero,
    max_eq_left (sub_nonneg.mpr h)]

/-- The checked score is the sum of the split rectangles in real coordinates. -/
theorem Cell.cast_score (C : Cell) (e : ℕ) :
    let m := (e + 1) / 2
    let z i : ℝ := (C.cut m i).val
    let D : ℝ := C.split.val
    let cap i := occupancy e 60 m (word m i)
    (C.score e).val = (∑ i ∈ Finset.range m, (min (cap i) 2 : ℕ) *
      (min D (z (i + 1)) - min D (z i))) +
      ∑ i ∈ Finset.range m, (cap i : ℝ) * (max 0 (z (i + 1) - D) - max 0 (z i - D)) := by
  let m := (e + 1) / 2
  let z (i : ℕ) : ℝ := (C.cut m i).val
  let D : ℝ := C.split.val
  let cap (i : ℕ) := occupancy e 60 m (word m i)
  let w (i : ℕ) := (min (cap i) 2 : ℕ) * (min D (z (i + 1)) - min D (z i)) +
    (cap i : ℝ) * (max 0 (z (i + 1) - D) - max 0 (z i - D))
  have hcast (i : ℕ) : ((C.term e m i).val : ℝ) = w i := by
    have hm : z i ≤ z (i + 1) := C.cut_mono m (by omega)
    have hL : min (z i) D ≤ min (z (i + 1)) D := min_le_min_right _ hm
    have hR : max 0 (z i - D) ≤ max 0 (z (i + 1) - D) :=
      max_le_max_left _ (sub_le_sub_right hm _)
    simp only [Cell.term, NQ.val_add, NQ.val_nsmul, NQ.val_tsub, NQ.val_min, Rat.cast_add,
      Rat.cast_mul, Rat.cast_max, Rat.cast_sub, Rat.cast_zero, Rat.cast_min, Rat.cast_natCast]
    change (min (cap i) 2 : ℕ) * max (min (z (i + 1)) D - min (z i) D) 0 +
      (cap i : ℝ) * max (max (z (i + 1) - D) 0 - max (z i - D) 0) 0 = _
    rw [max_eq_left (sub_nonneg.mpr hL), max_comm (z (i + 1) - D), max_comm (z i - D),
      max_eq_left (sub_nonneg.mpr hR), min_comm (z (i + 1)) D, min_comm (z i) D]
  have hfold (L : List ℕ) :
      (((L.foldr (fun i v => (C.term e m i).add v) (NQ.ofNat 0)).val : ℚ) : ℝ) =
        (L.map w).sum := by
    induction L with
    | nil => simp [NQ.val_ofNat]
    | cons i L ih =>
      simp only [List.foldr_cons, NQ.val_add, Rat.cast_add, hcast, ih, List.map_cons, List.sum_cons]
  have hr : (List.range m).toFinset = Finset.range m := by ext i; simp
  change ((C.score e).val : ℝ) = _
  rw [← Finset.sum_add_distrib, ← hr, List.sum_toFinset _ List.nodup_range]
  exact hfold _

/-- A cell's checked scalar gate and score imply the real width comparison. -/
theorem Cell.score_of_checked {C : Cell} {e : ℕ} (hgate : C.gate = true) (hscore : C.scoreOK e = true) :
    (C.score e).val < (e : ℝ) * ((2 * C.lower.val - 1 / 6) / 7) := by
  have h := (NQ.lt_iff _ _).mp hscore
  have h' : ((C.score e).val : ℝ) <
      (((NQ.ofFrac e 7).mul ((NQ.nsmul 2 C.lower).tsub (NQ.ofFrac 1 6))).val : ℝ) := by
    exact_mod_cast h
  have hramp := (Cell.bounds hgate).2.2.2.2.2.2
  simp only [NQ.val_mul, NQ.val_ofFrac e (by decide : 0 < 7), NQ.val_tsub,
    NQ.val_nsmul, NQ.val_ofFrac 1 (by decide : 0 < 6), Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_div, Rat.cast_max, Rat.cast_sub, Rat.cast_zero, Nat.cast_ofNat, Nat.cast_one] at h'
  norm_num at h'
  rw [max_eq_left (sub_nonneg.mpr hramp)] at h'
  nlinarith only [h']

/-- Checked score and scalar gates are available at every cell and finite order. -/
theorem cell_checks {C : Cell} {e : ℕ} (hC : C ∈ cells) (he : e ∈ orders) :
    C.gate = true ∧ (C.score e).val < (e : ℝ) * ((2 * C.lower.val - 1 / 6) / 7) := by
  obtain ⟨hgate, hscore⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp cells_ok C hC)
  exact ⟨hgate, Cell.score_of_checked hgate (List.all_eq_true.mp hscore e he)⟩

/-- The eight rectangles cover the closed shifted cutoff and minimum ranges. -/
theorem cells_cover {s a : ℝ} (hs₀ : 256 / 825 ≤ s) (hs₁ : s ≤ 19 / 60)
    (ha₀ : 3 / 100 ≤ a) (ha₁ : a ≤ 17 / 200) :
    ∃ C ∈ cells, (C.lower.val : ℝ) ≤ s ∧ s ≤ C.upper.val ∧ (C.small.val : ℝ) ≤ a ∧ a ≤ C.large.val := by
  have hs : ∃ q ∈ cutoffStrips, (q.1.val : ℝ) ≤ s ∧ s ≤ q.2.val := by
    by_cases h : s ≤ 2069 / 6600
    · exact ⟨(⟨256, 824⟩, ⟨2069, 6599⟩), by simp [cutoffStrips], by
        simpa [NQ.val, NQ.den] using And.intro hs₀ h⟩
    · exact ⟨(⟨2069, 6599⟩, ⟨19, 59⟩), by simp [cutoffStrips], by
        simpa [NQ.val, NQ.den] using And.intro (le_of_not_ge h) hs₁⟩
  have ha : ∃ q ∈ minimumStrips, (q.1.val : ℝ) ≤ a ∧ a ≤ q.2.val := by
    by_cases h₁ : a ≤ 7 / 160
    · exact ⟨(⟨3, 99⟩, ⟨7, 159⟩), by simp [minimumStrips], by
        simpa [NQ.val, NQ.den] using And.intro ha₀ h₁⟩
    by_cases h₂ : a ≤ 23 / 400
    · exact ⟨(⟨7, 159⟩, ⟨23, 399⟩), by simp [minimumStrips], by
        simpa [NQ.val, NQ.den] using And.intro (le_of_not_ge h₁) h₂⟩
    by_cases h₃ : a ≤ 57 / 800
    · exact ⟨(⟨23, 399⟩, ⟨57, 799⟩), by simp [minimumStrips], by
        simpa [NQ.val, NQ.den] using And.intro (le_of_not_ge h₂) h₃⟩
    · exact ⟨(⟨57, 799⟩, ⟨17, 199⟩), by simp [minimumStrips], by
        simpa [NQ.val, NQ.den] using And.intro (le_of_not_ge h₃) ha₁⟩
  obtain ⟨x, hx, hxl, hxu⟩ := hs
  obtain ⟨y, hy, hyl, hyu⟩ := ha
  refine ⟨⟨x.1, x.2, y.1, y.2⟩, ?_, hxl, hxu, hyl, hyu⟩
  exact List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩

end Erdos361.Certificates.Row16G15Shifted
