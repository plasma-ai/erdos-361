module

public import Erdos361.Exact.TenSideLowestCores
import Erdos361.Exact.TenSideLowestCert
import Erdos361.Exact.TenSideLowestEight
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The limiting tripled-window inequality at equality -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Reciprocal.TenSideLowest

open Shared
open Certificates.Row3Triples (known_sound_strict core50_sound_strict)

/-- The improved rate holds uniformly in both cutoffs. -/
theorem tripled_gate : FiniteTripledGate :=
  finiteTripledGate ⟨known_sound_strict, core50_sound_strict⟩ eightGate

/-- At positive least scale, the finite tripled gate bounds the two limiting windows.
Inward trim retains both cutoffs at the tripled budget boundary. -/
theorem tripled_window {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 < a) (ha' : a ≤ 19 / 440) (hm : P (67 / 220) = 3 / 55) :
    Tripled P a := by
  intro t u ht hu htc huc hbud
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
  have hfinite := tripled_gate U S P a hP hS ha.le ha' hm (24 / 67 - 1791 / 5000) (by norm_num)
  rw [show (1791 / 5000 : ℝ) + (24 / 67 - 1791 / 5000) = 24 / 67 by ring] at hfinite
  have hle : ∀ᶠ n in (U : Filter ℕ),
      ((rowResidues (S n) (y n) (T 0 n)).card : ℝ) / n +
        ((rowResidues (S n) (y n) (T 1 n)).card : ℝ) / n ≤
        (24 / 67) * ((y n : ℝ) / n) := by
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
  exact le_of_tendsto_of_tendsto ((hcard 0).add (hcard 1))
    (hy.tendsto.const_mul (24 / 67)) hle

end Erdos361.Reciprocal.TenSideLowest
