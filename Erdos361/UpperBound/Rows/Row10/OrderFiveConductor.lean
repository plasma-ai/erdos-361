module

public import Erdos361.UpperBound.Rows.Row10.ConductorLabels
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The order-five upper-cutoff conductor bound -/

@[expose] public section

open Filter

namespace Erdos361.Row10

open Certificates.T1Conductor

/-- The four support cases at target four give the order-five mass bound. -/
theorem orderFive_wordRows_bound {s : ℝ} {u : ℕ → ℝ} (hlo : 9 / 22 ≤ s) (hhi : s ≤ 17 / 36)
    (h : WordRows 5 4 s s u) : ∑ r ∈ Finset.range 5, u r ≤ 2 * s - 1 / 4 := by
  have hsum : ∑ r ∈ Finset.range 5, u r = u 0 + u 1 + u 2 + u 3 := by
    norm_num [Finset.sum_range_succ, h.absent]
  rw [hsum]
  have hsite := h.site 0
  have hmax2 : max 0 (2 * s - 1) = 0 := max_eq_left (by linarith)
  have hmax3 : max 0 (3 * s - 1) = 3 * s - 1 := max_eq_right (by linarith)
  have hmax4 : max 0 (4 * s - 1) = 4 * s - 1 := max_eq_right (by linarith)
  have h2 : 2 * u 2 ≤ s - u 0 ∧ 2 * u 2 ≤ 3 * s - 1 := by
    by_cases hp : 0 < u 2
    · have hr := h.word [2, 2] (by simpa using hp) (by decide)
      norm_num at hr
      rw [hmax2] at hr
      constructor <;> linarith
    · constructor <;> linarith
  by_cases h1 : 0 < u 1 <;> by_cases h3 : 0 < u 3
  · have hr := (h.word [1, 3] (by simp [h1, h3]) (by decide)).2
    norm_num at hr
    rw [hmax2] at hr
    linarith [h2.2]
  · have hr := (h.word [1, 1, 1, 1] (by simpa using h1) (by decide)).2
    norm_num at hr
    rw [hmax4] at hr
    linarith [h2.1]
  · have hr := (h.word [3, 3, 3] (by simpa using h3) (by decide)).2
    norm_num at hr
    rw [hmax3] at hr
    linarith [h2.1]
  · linarith [h2.1]

/-- An order-five conductor at the cutoff prevents strict excess over the row 10 ramp. -/
theorem profile_le_of_orderFive_conductor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) (hlo : 9 / 22 ≤ s) (hhi : s ≤ 17 / 36)
    (hC : HasConductor U S 5 s) : P s ≤ (2 * s - 1 / 4) / 5 := by
  have ht := hC.labelTail
  have hs : 0 ≤ s := by linarith
  obtain ⟨t, ht0, htarget⟩ := exists_nonzero_conductor_target hP (by linarith) ht
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U hs 5
  have hrows := conductorProfileRows (by decide : 0 < 5) hP hL hs hs le_rfl (by linarith) htarget ht
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let q := Units.mk0 (t * (4 : ZMod 5)) (mul_ne_zero ht0 (by decide))
  have hq : (q : ZMod 5) * ((4 : ℕ) : ZMod 5) = t := by
    change t * 4 * 4 = t
    rw [mul_assoc, show (4 : ZMod 5) * 4 = 1 by decide, mul_one]
  have hbound := orderFive_wordRows_bound hlo hhi (wordRows_of_relabeling hrows (by decide) q hq)
  rw [sum_relabeling, sum_labelMass hP.toIsProfile hL] at hbound
  norm_num at hbound
  linarith

end Erdos361.Row10
