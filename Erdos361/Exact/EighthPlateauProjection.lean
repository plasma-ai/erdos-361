module

public import Erdos361.Exact.EighthPlateauData
import Erdos361.Exact.EighthPlateauGap
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.SurplusWord
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-! # The shortened triple above three eighths -/

@[expose] public section

open Filter Finset Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Each label of a shorter prefix carries at most half the full cutoff
in units of the label spacing. -/
private theorem eighth_plateau_support (D : EighthPlateauData U S P a s)
    {t : ℝ} {T : ℕ → ℕ} {e : ℕ} [NeZero e] {A : Finset (ZMod e)}
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t)) (hle : ∀ n, (T n : ℝ) ≤ s * n)
    (hA : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ T n → (z : ZMod e) ∈ A) :
    (e : ℝ) * P t ≤ A.card * (s / 2) := by
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U (by linarith [D.hl] : 0 ≤ s) e
  have hmass : (e : ℝ) * P t ≤ ∑ r ∈ A, μ r := by
    apply le_of_tendsto_of_tendsto
      ((profileAlongCutoffs U S P D.hP.toIsProfile _ _ hT).const_mul (e : ℝ))
      (tendsto_finsetSum A fun r _ => hL.mass r)
    filter_upwards [hA] with n hn
    have hsum : ∑ r ∈ A, (labelMembers (S n) (T n) e r).card =
        semigroupPrefixCard (S n) (T n) := by
      rw [← sum_labelMembers_card (e := e)]
      refine sum_subset (subset_univ A) fun r _ hr => ?_
      refine card_eq_zero.mpr (eq_empty_of_forall_notMem fun z hz => hr ?_)
      obtain ⟨_, hzT, hzS, hzr⟩ := mem_labelMembers.mp hz
      exact hzr ▸ hn z hzS hzT
    rw [← mul_div_assoc, ← sum_div, ← mul_sum, ← Nat.cast_sum, ← hsum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg e)
    apply Nat.cast_le.mpr
    refine sum_le_sum fun r _ => card_le_card fun z hz => ?_
    obtain ⟨hz0, hzT, hzS, hzr⟩ := mem_labelMembers.mp hz
    exact mem_labelMembers.mpr ⟨hz0, hzT.trans (Nat.le_floor (hle n)), hzS, hzr⟩
  exact hmass.trans (by simpa using sum_le_sum (s := A) fun r _ => eighth_plateau_gap D hL r)

/-- If three windows exceed one period, the common support occupies at
most three eighths of its quotient. The gap bound then contradicts the
mass left after shortening the prefix. -/
theorem eighth_plateau_projection (D : EighthPlateauData U S P a s) (ha : 1 / 8 < a) :
    windowMass P a (min s ((1 + a) / 3)) ≤ a / 3 := by
  classical
  set t := min s ((1 + a) / 3)
  have hl : 3 / 8 ≤ t := le_min D.hl (by linarith)
  have hts : t ≤ s := min_le_left _ _
  have hbud : 3 * t ≤ 1 + a := by linarith [show t ≤ (1 + a) / 3 from min_le_right _ _]
  have hp : 3 * s / 16 < P t := by
    linarith [profile_sub_le D.hP.toIsProfile hts, D.hm, D.hu]
  by_contra! h
  have hy := leastPositive_actualPeriod D.hP D.ha
  let tv : Fin 3 → ℝ := fun _ => t
  obtain ⟨T, hle, hT, hbudget, hnest, -⟩ := inwardTrim U S P _ a (fun n => n) 1 3 tv
    D.hP.toIsProfile hy (tendsto_natCast_div_self D.hP.le_atTop) (by linarith)
    (fun _ => show 0 ≤ t by linarith) (by simpa [tv] using hbud)
  have hsur : a < ∑ i, windowMass P a (tv i) := by
    simp [tv]
    linarith
  obtain ⟨e, b, A, he, -, hev, -, -, -, hrank, hsub, -⟩ :=
    surplusWord D.hP (D.hS.mono fun _ hn => hn.1) hy (by decide : 2 ≤ 3) hT hbudget
      (fun i j h => Eventually.of_forall (hnest i j h)) hsur
  have hsame (i : Fin 3) : A i = A 0 := (hsub i 0 le_rfl).antisymm (hsub 0 i le_rfl)
  rw [Fin.sum_univ_three, hsame 1, hsame 2] at hrank
  have hcard : 8 * ((A 0).card : ℝ) ≤ 3 * e := by
    exact_mod_cast (show 8 * (A 0).card ≤ 3 * e by omega)
  let _ : NeZero e := ⟨by omega⟩
  have hmass := eighth_plateau_support (t := t) (A := A 0) D (hT 0)
    (fun n => (hle 0 n).trans (mul_le_mul_of_nonneg_right hts (Nat.cast_nonneg n))) (by
      filter_upwards [hev] with n hn z hz hzT
      rw [← hn.2.2 0, ← ZMod.cast_natCast hn.1 z]
      exact mem_image_of_mem _ (natCast_mem_rowResidues hz hzT))
  have he' : (0 : ℝ) < e := Nat.cast_pos.mpr (by omega)
  linarith [mul_lt_mul_of_pos_left hp he', mul_le_mul_of_nonneg_right hcard
    (show 0 ≤ s by linarith)]

end Erdos361.Reciprocal
