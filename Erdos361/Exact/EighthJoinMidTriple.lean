module

public import Erdos361.Exact.EighthJoinData
import all Erdos361.UpperBound.Rows.Row4.LargeTripleSaturated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The mixed triple at the switch to the order-five rise -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- At order eight only the equal ranks need the quarter-window
estimate. At large orders the purity estimate alone gives strict
loss after charging the short slot at most a third of the ranks. -/
theorem eighth_join_mid_triple {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : EighthJoinData U S P a)
    (hl : 1 / 9 ≤ a) (hu : a ≤ 18 / 145) (hc : LongThirdCap U S P) :
    2 * windowMass P a (23 / 60) + windowMass P a (23 / 60 - a) ≤ a := by
  by_contra! ht
  obtain ⟨e, i, j, he, hdiv, hrank, hj, hsub, hδ, hi, -, hp, hv⟩ :=
    Row4.largeTriple_rankRows D.hP (D.hS.mono fun _ hn => hn.1) hl (by linarith) ht
  have hm : windowMass P a (23 / 60) + windowMass P a (23 / 60 - a) +
      P (23 / 60 - 2 * a) = 1 / 12 := by
    unfold windowMass
    rw [show 23 / 60 - a - a = 23 / 60 - 2 * a by linarith]
    linarith [D.hm]
  rcases lt_or_ge e 11 with h | h
  · have h₁₀ : e ≠ 10 := by rintro rfl; exact hdiv (by decide)
    have hcases : (e = 8 ∧ i = 3 ∧ j = 3) ∨ (e = 8 ∧ j = 1) ∨ (e = 9 ∧ j = 2) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hq := hc (leastPositive_actualPeriod D.hP (by linarith)) (23 / 60 - a)
        (23 / 60 - a) (by linarith) (by linarith) (by linarith)
      norm_num at hi hp
      linarith only [hm, hi, hp, hq, hu]
    all_goals
      norm_num at hδ hp hv
      linarith only [hm, hδ, hp, hv, hl, hu]
  have he' : (11 : ℝ) ≤ e := by exact_mod_cast h
  have hr : 3 * (j : ℝ) ≤ e + 1 := by exact_mod_cast (show 3 * j ≤ e + 1 by omega)
  have hcharge := mul_le_mul_of_nonneg_right hr
    (show 0 ≤ 4 * (23 / 60 : ℝ) - 1 - 4 * a by linarith)
  nlinarith only [hp, hv, hδ, hcharge, he', hl, mul_le_mul_of_nonneg_left hl
    (Nat.cast_nonneg e), congrArg (fun x : ℝ => (e : ℝ) * x) hm]

end Erdos361.Reciprocal
