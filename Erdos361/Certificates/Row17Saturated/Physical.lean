module

public import Erdos361.Certificates.Row17Saturated.Sound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Real constraints used by the small saturated-label duals -/

@[expose] public section

namespace Erdos361.Certificates.Row17Saturated

variable {k : ℕ}


/-- Physical estimates for a point in one of the finitely many phases. -/
structure Physical (ctx : Context k) (phase : Phase k) (x : Coord k → ℝ) : Prop where
  minCutoff : 1 / 3 ≤ x cutoff
  maxCutoff : x cutoff ≤ 1 / 2
  zeroWidth : x zero ≤ x cutoff
  width : ∀ i, phase i ≠ 0 → x (mass i) + x (least i) ≤ x cutoff
  cost : ∀ c ∈ ctx.support, ∀ word : List (Fin k),
    (c + (word.map ctx.label).sum) % ctx.order = ctx.target →
    (∀ i ∈ word, phase i ≠ 0) → 1 / 2 ≤ (word.map (fun i => x (least i))).sum
  arity : ∀ i, 2 ≤ ctx.arity i
  low : ∀ i, phase i = 1 → (ctx.arity i : ℝ) * x (least i) + x cutoff ≤ 1
  middle : ∀ i, phase i = 2 → (1 ≤ (ctx.arity i : ℝ) * x (least i) + x cutoff) ∧
    (ctx.arity i : ℝ) * x (least i) ≤ 1
  high : ∀ i, phase i = 3 → 1 ≤ (ctx.arity i : ℝ) * x (least i)
  reflect : ∀ i, phase i ≠ 0 →
    x cutoff - x zero ≤ max ((1 - (ctx.arity i : ℝ) * x (least i)) / 2)
      (x cutoff - (1 - (ctx.arity i : ℝ) * x (least i)) / 2)
  early : ∀ i, phase i ≠ 0 →
    (ctx.arity i : ℝ) * (x (mass i) - max 0 (x cutoff - 1 / (ctx.arity i : ℝ))) ≤
      x zero + max 0 (1 - (ctx.arity i : ℝ) * x (least i) - x cutoff)

private theorem late_width {ctx : Context k} {phase : Phase k} {x : Coord k → ℝ}
    (h : Physical ctx phase x) (i : Fin k) :
    ((late ctx i).map fun (j, c) => (c : ℝ) * x j).sum - (lateBound ctx i : ℝ) =
      -(ctx.arity i : ℝ) * max 0 (x cutoff - 1 / (ctx.arity i : ℝ)) := by
  by_cases hh : 3 ≤ ctx.arity i
  · have h₃ : (3 : ℝ) ≤ ctx.arity i := by exact_mod_cast hh
    have hp : (0 : ℝ) < ctx.arity i := by linarith
    have hfrac : 1 / (ctx.arity i : ℝ) ≤ 1 / 3 := by
      apply one_div_le_one_div_of_le (by norm_num) h₃
    have hc := hfrac.trans h.minCutoff
    simp only [late, lateBound, hh, reduceIte, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Int.cast_neg, Int.cast_natCast, Int.cast_one, max_eq_right (sub_nonneg.mpr hc)]
    field_simp
    ring
  · have hh₂ : ctx.arity i = 2 := by have := h.arity i; omega
    have hc : x cutoff - 1 / (ctx.arity i : ℝ) ≤ 0 := by rw [hh₂]; simpa using sub_nonpos.mpr h.maxCutoff
    rw [max_eq_left hc]
    simp [late, lateBound, hh]

private theorem mapped_neg_two (word : List (Fin k)) (x : Coord k → ℝ) :
    (word.map fun i => (-2 : ℝ) * x (least i)).sum = -2 * (word.map (fun i => x (least i))).sum := by
  induction word with
  | nil => simp
  | cons i tail ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Each legal certificate row follows from the phase's physical constraints. -/
theorem physical_row {ctx : Context k} {phase : Phase k} {x : Coord k → ℝ}
    (h : Physical ctx phase x) (row : Row k) (hallow : row.allowed ctx phase = true) :
    (row.line ctx).eval x ≤ (row.line ctx).bound := by
  cases row with
  | zeroWidth =>
      simp [Row.line, Line.eval]
      linarith [h.zeroWidth]
  | width i =>
      have hp : phase i ≠ 0 := by simpa [Row.allowed] using hallow
      simp [Row.line, Line.eval]
      linarith [h.width i hp]
  | word c letters =>
      simp only [Row.allowed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hallow
      obtain ⟨⟨hc, htarget⟩, hphase⟩ := hallow
      have hw := h.cost c hc letters htarget hphase
      simp only [Row.line, Line.eval, List.map_map, Function.comp_def, Int.cast_ofNat,
        Int.cast_neg, mapped_neg_two]
      norm_num
      linarith
  | lowCut i =>
      have hp : phase i = 1 := by simpa [Row.allowed] using hallow
      simpa [Row.line, Line.eval] using h.low i hp
  | lowMissing i =>
      have hp : phase i = 1 := by simpa [Row.allowed] using hallow
      have hc := h.low i hp
      have href := h.reflect i (by simp [hp])
      rw [max_eq_left (by linarith)] at href
      simp [Row.line, Line.eval]
      linarith
  | lowCharge i =>
      have hp : phase i = 1 := by simpa [Row.allowed] using hallow
      have hc := h.low i hp
      have he := h.early i (by simp [hp])
      rw [max_eq_right (by linarith : 0 ≤ 1 - (ctx.arity i : ℝ) * x (least i) - x cutoff)] at he
      have hl := late_width h i
      simp [Row.line, Line.eval]
      linarith
  | middleLower i =>
      have hp : phase i = 2 := by simpa [Row.allowed] using hallow
      have hm := (h.middle i hp).1
      simp [Row.line, Line.eval]
      linarith
  | middleUpper i =>
      have hp : phase i = 2 := by simpa [Row.allowed] using hallow
      simpa [Row.line, Line.eval] using (h.middle i hp).2
  | middleMissing i =>
      have hp : phase i = 2 := by simpa [Row.allowed] using hallow
      have hc := (h.middle i hp).1
      have href := h.reflect i (by simp [hp])
      rw [max_eq_right (by linarith)] at href
      simp [Row.line, Line.eval]
      linarith
  | middleCharge i =>
      have hp : phase i = 2 := by simpa [Row.allowed] using hallow
      have hc := (h.middle i hp).1
      have he := h.early i (by simp [hp])
      rw [max_eq_left (by linarith : 1 - (ctx.arity i : ℝ) * x (least i) - x cutoff ≤ 0)] at he
      have hl := late_width h i
      simp [Row.line, Line.eval]
      linarith
  | highCut i =>
      have hp : phase i = 3 := by simpa [Row.allowed] using hallow
      have hh := h.high i hp
      simp [Row.line, Line.eval]
      linarith

/-- Apply the checked box at a physical point. -/
theorem physical_bound {ctx : Context k} {table : Array (Cert k)} {phase : Phase k} {x : Coord k → ℝ}
    (hcheck : TableOK ctx table) (h : Physical ctx phase x)
    (hbox : ∀ i, (lower6 i : ℝ) ≤ 6 * x i ∧ 6 * x i ≤ (upper6 phase i : ℝ)) :
    dot x (objective ctx.order) + ctx.order ≤ 0 :=
  table_sound hcheck phase x hbox (fun row => physical_row h row)

end Erdos361.Certificates.Row17Saturated
