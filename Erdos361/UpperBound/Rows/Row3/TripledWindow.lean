module

public import Erdos361.UpperBound.Rows.Row3.Eight
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Row 3: the limiting tripled-window inequality -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Row3

open Shared

/-- At positive least scale, the finite tripled gate bounds the two limiting windows.
Inward trim retains both cutoffs at the tripled budget boundary. -/
theorem tripled_window {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t u : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 < a) (ha' : a ≤ 19 / 440) (hex : 3 / 55 < P (67 / 220))
    (ht : 0 ≤ t) (hu : 0 ≤ u) (htc : t ≤ 67 / 220) (huc : u ≤ 67 / 220)
    (hbud : 3 * (t + u) ≤ 1 + a) :
    windowMass P a t + windowMass P a u ≤ (24 / 67) * a := by
  let y (n : ℕ) := leastPositive (S n)
  have hy : IsActualPeriod U S y a := Row2.minimumPeriod hP (hS.mono fun _ hn => hn.2) ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  let sample : Fin 6 → ℝ := ![t, u, t, u, t, u]
  have hsample (i : Fin 6) : 0 ≤ sample i := by
    fin_cases i <;> first | exact ht | exact hu
  have hsum : (∑ i, sample i) ≤ 1 + a := by
    simp [sample, Fin.sum_univ_succ]
    linarith
  obtain ⟨T, hTle, -, hbudget, horder, hcard⟩ := inwardTrim U S P y a (fun n => n) 1 6
    sample hP.toIsProfile hy hone (by linarith) hsample hsum
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hη : 0 < ε / a := div_pos hε ha
  have hfinite := finiteTripledGate eightGate U S P a hP hS ha.le ha' hex (ε / a) hη
  have hle : ∀ᶠ n in (U : Filter ℕ),
      ((rowResidues (S n) (y n) (T 0 n)).card : ℝ) / n +
        ((rowResidues (S n) (y n) (T 1 n)).card : ℝ) / n ≤
        (24 / 67 + ε / a) * ((y n : ℝ) / n) := by
    filter_upwards [hbudget, hfinite] with n hn hfn
    have heq (i j : Fin 6) (h : sample i = sample j) : T i n = T j n :=
      le_antisymm (horder i j h.le n) (horder j i h.ge n)
    have hT₂ := heq 2 0 rfl
    have hT₃ := heq 3 1 rfl
    have hT₄ := heq 4 0 rfl
    have hT₅ := heq 5 1 rfl
    have hs : (∑ i, T i n) = 3 * (T 0 n + T 1 n) := by
      rw [Fin.sum_univ_six, hT₂, hT₃, hT₄, hT₅]
      omega
    rw [hs] at hn
    have hcut (i : Fin 6) (hi : sample i ≤ (67 / 220 : ℝ)) : T i n ≤ ⌊(67 / 220 : ℝ) * n⌋₊ :=
      Nat.le_floor ((hTle i n).trans (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg n)))
    have hcount := hfn (T 0 n) (T 1 n) (hcut 0 htc) (hcut 1 huc) hn
    rw [← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hcount (Nat.cast_nonneg n)
  have hlim := le_of_tendsto_of_tendsto ((hcard 0).add (hcard 1))
    (hy.tendsto.const_mul (24 / 67 + ε / a)) hle
  refine hlim.trans_eq ?_
  rw [add_mul, div_mul_cancel₀ ε ha.ne']

end Erdos361.Row3
