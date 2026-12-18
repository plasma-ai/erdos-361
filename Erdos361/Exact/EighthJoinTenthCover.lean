module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A cover by incompatible intervals at one tenth

The interval from 144 to 264 has ten gaps and twelve groups of
remaining intervals. Each group can carry mass on at most one of
its intervals. Their widths sum to 23.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem two {a b w : ℝ} (ha : a ≤ w) (hb : b ≤ w)
    (hab : a ≤ 0 ∨ b ≤ 0) : a + b ≤ w := by
  rcases hab with h | h <;> linarith

private theorem three {a b c w : ℝ} (ha : a ≤ w) (hb : b ≤ w) (hc : c ≤ w)
    (hab : a ≤ 0 ∨ b ≤ 0) (hac : a ≤ 0 ∨ c ≤ 0) (hbc : b ≤ 0 ∨ c ≤ 0) :
    a + b + c ≤ w := by
  rcases le_or_gt a 0 with h | h
  · linarith [two hb hc hbc]
  · linarith [hab.resolve_left h.not_ge, hac.resolve_left h.not_ge]

private theorem four {a b c d w : ℝ} (ha : a ≤ w) (hb : b ≤ w) (hc : c ≤ w) (hd : d ≤ w)
    (hab : a ≤ 0 ∨ b ≤ 0) (hac : a ≤ 0 ∨ c ≤ 0) (had : a ≤ 0 ∨ d ≤ 0)
    (hbc : b ≤ 0 ∨ c ≤ 0) (hbd : b ≤ 0 ∨ d ≤ 0) (hcd : c ≤ 0 ∨ d ≤ 0) :
    a + b + c + d ≤ w := by
  rcases le_or_gt a 0 with h | h
  · linarith [three hb hc hd hbc hbd hcd]
  · linarith [hab.resolve_left h.not_ge, hac.resolve_left h.not_ge, had.resolve_left h.not_ge]

/-- For each pair the last three indices give the extra copies of
the first interval, the copies of the second, and the minimum terms. -/
theorem eighth_tenth_cover (Q : ℕ → ℝ)
    (cap : ∀ i w : ℕ, Q (i + w) - Q i ≤ w)
    (bad : ∀ i w j z h l k : ℕ,
      (0 < i ∧ 0 < j ∧
        let L := i + h * i + l * j + k * 144
        let R := i + w + h * (i + w) + l * (j + z) + k * 144
        (888 ≤ L ∧ R ≤ 900) ∨ (336 ≤ L ∧ R ≤ 360)) →
      Q (i + w) - Q i ≤ 0 ∨ Q (j + z) - Q j ≤ 0) :
    Q 264 - Q 144 ≤ 23 := by
  have e148 := or_self_iff.mp (bad 148 2 148 2 0 5 0 (by decide))
  have e150 := or_self_iff.mp (bad 150 3 150 3 0 3 2 (by decide))
  have e153 := or_self_iff.mp (bad 153 3 153 3 0 2 3 (by decide))
  have e156 := or_self_iff.mp (bad 156 6 156 6 0 1 4 (by decide))
  have e168 := or_self_iff.mp (bad 168 12 168 12 0 0 5 (by decide))
  have e186 := or_self_iff.mp (bad 186 3 186 3 0 3 1 (by decide))
  have e192 := or_self_iff.mp (bad 192 24 192 24 0 0 1 (by decide))
  have e222 := or_self_iff.mp (bad 222 3 222 3 0 3 0 (by decide))
  have e228 := or_self_iff.mp (bad 228 6 228 6 0 1 3 (by decide))
  have e248 := or_self_iff.mp (bad 248 4 248 4 0 2 1 (by decide))
  have g162 := four (cap 162 1) (cap 183 1) (cap 243 1) (cap 261 1)
    (bad 162 1 183 1 0 4 0 (by decide)) (bad 162 1 243 1 0 3 0 (by decide))
    (bad 162 1 261 1 2 1 1 (by decide)) (bad 183 1 243 1 1 1 2 (by decide))
    (bad 183 1 261 1 1 2 0 (by decide)) (bad 243 1 261 1 1 1 1 (by decide))
  have g163 := four (cap 163 1) (cap 185 1) (cap 189 1) (cap 259 1)
    (bad 163 1 185 1 0 1 0 (by decide)) (bad 163 1 189 1 1 3 0 (by decide))
    (bad 163 1 259 1 2 1 1 (by decide)) (bad 185 1 189 1 0 3 1 (by decide))
    (bad 185 1 259 1 1 2 0 (by decide)) (bad 189 1 259 1 1 2 0 (by decide))
  have g164 := three (cap 164 1) (cap 184 1) (cap 260 1)
    (bad 164 1 184 1 0 1 0 (by decide)) (bad 164 1 260 1 2 1 1 (by decide))
    (bad 184 1 260 1 1 2 0 (by decide))
  have g147 := three (cap 147 1) (cap 165 1) (cap 190 1)
    (bad 147 1 165 1 2 1 2 (by decide)) (bad 147 1 190 1 0 1 0 (by decide))
    (bad 165 1 190 1 0 1 0 (by decide))
  have g166 := three (cap 166 1) (cap 247 1) (cap 252 1)
    (bad 166 1 247 1 2 1 1 (by decide)) (bad 166 1 252 1 2 1 1 (by decide))
    (bad 247 1 252 1 0 2 1 (by decide))
  have g167 := four (cap 167 1) (cap 191 1) (cap 219 1) (cap 225 1)
    (bad 167 1 191 1 0 1 0 (by decide)) (bad 167 1 219 1 0 2 2 (by decide))
    (bad 167 1 225 1 3 1 0 (by decide)) (bad 191 1 219 1 1 1 2 (by decide))
    (bad 191 1 225 1 1 1 2 (by decide)) (bad 219 1 225 1 0 3 0 (by decide))
  have g220 := three (cap 220 2) (cap 226 2) (cap 262 2)
    (bad 220 2 226 2 1 2 0 (by decide)) (bad 220 2 262 2 0 2 1 (by decide))
    (bad 226 2 262 2 0 2 1 (by decide))
  have g238 := two (cap 238 2) (cap 253 2)
    (bad 238 2 253 2 0 2 1 (by decide))
  have g144 := cap 144 3
  have g180 := two (cap 180 3) (cap 240 3)
    (bad 180 3 240 3 1 1 2 (by decide))
  have g216 := two (cap 216 3) (cap 244 3)
    (bad 216 3 244 3 0 1 3 (by decide))
  have g234 := two (cap 234 4) (cap 255 4)
    (bad 234 4 255 4 0 2 1 (by decide))
  norm_num at e148 e150 e153 e156 e168 e186 e192 e222 e228 e248
  norm_num at g162 g163 g164 g147 g166 g167 g220 g238 g144 g180
  norm_num at g216 g234
  linarith only [e148, e150, e153, e156, e168, e186, e192, e222, e228, e248, g162,
    g163, g164, g147, g166, g167, g220, g238, g144, g180, g216, g234]

end Erdos361.Reciprocal
