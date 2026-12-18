module

public import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.ConductorBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The order-eight conductor ceiling -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361

/-- At target label four modulo eight, a zero tail below the two-slot ceiling forces the
order-eight mass bound at the cutoff `s`. -/
theorem profile_le_of_orderEightConductor {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s C : ℝ} {μ lam : ZMod 8 → ℝ} (hGrowth : Shared.SumsetGrowth)
    (hP : StandingProfile l S P a) (hL : LabelProfile l S s 8 μ lam) (hs : 1 / 4 ≤ s)
    (hb : ∀ᶠ n : ℕ in l, (n : ZMod 8) = 4) (hC : 0 ≤ C) (hCs : C ≤ s)
    (hC₂ : C ≤ 1 - 2 * s) (htail : LabelTail l S 8 0 C) :
    P s ≤ (3 * s - 1 / 2) / 8 := by
  have hs₀ : 0 ≤ s := by linarith
  have ha₀ : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have hzero : μ 0 ≤ s := (labelMass_le_width (by decide) hP hs₀ hL 0).trans
    (max_le hs₀ (by linarith))
  have hshort {k : ℕ} (hk : k ≤ 2) (r : Fin k → ZMod 8) (hr : ∑ i, r i = 4)
      (hpos : ∀ i, 0 < μ (r i)) : ∑ i, μ (r i) ≤ 0 := by
    have ht : LabelTail l S 8 (4 - ∑ i, r i) C := by simpa only [hr, sub_self] using htail
    have hrow := labelTailRow hP hL hs₀ (by decide) hb r hpos hC ht
    have hle := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ 2 by exact_mod_cast hk) hs₀
    linarith
  have hsingle : μ 4 = 0 := by
    apply le_antisymm _ (labelMass_nonneg hL 4)
    by_contra! hpos
    have h := hshort (k := 1) (by decide) (fun _ => 4) (by simp) (fun _ => hpos)
    exact (not_lt_of_ge (by simpa using h : μ 4 ≤ 0)) hpos
  have hpair (r t : ZMod 8) (_hr : r ≠ 0) (_ht : t ≠ 0) (hsum : r + t = 4) :
      ¬ (0 < μ r ∧ 0 < μ t) := by
    rintro ⟨hrpos, htpos⟩
    have h := hshort (k := 2) (by decide) ![r, t] (by simpa [Fin.sum_univ_two] using hsum)
      (by intro i; fin_cases i <;> assumption)
    simp [Fin.sum_univ_two] at h
    linarith
  have hfour (r : ZMod 8) (hr : 4 * r = 4) (hrpos : 0 < μ r) : 4 * μ r ≤ (s - μ 0) + 4 * s - 1 := by
    let word : Fin 4 → ZMod 8 := fun _ => r
    have hsum : ∑ i, word i = 4 := by simpa [word, nsmul_eq_mul] using hr
    have hcost : LabelCost l S 8 (4 - ∑ i, word i) 0 := by
      simpa only [hsum, sub_self] using labelCost_zero (l := l) (S := S) 8
    have hdef := labelDeficitRow hGrowth hP hL hs₀ (by decide) hb (h := 4) (by decide)
      word (fun _ => hrpos) (by norm_num) hcost htail
    have hCmax : max 0 (C - s) = 0 := max_eq_left (sub_nonpos.mpr hCs)
    have h4max : max 0 (4 * s - 1) = 4 * s - 1 := max_eq_right (by linarith)
    norm_num [word, hCmax, h4max, nsmul_eq_mul] at hdef
    linarith
  have hmass := orderEightConductorMass hs (sub_nonneg.mpr hzero) (by ring : μ 0 = s - (s - μ 0))
    (labelMass_nonneg hL) hsingle hpair hfour
  rw [sum_labelMass hP.toIsProfile hL] at hmass
  norm_num at hmass
  linarith

end Erdos361
