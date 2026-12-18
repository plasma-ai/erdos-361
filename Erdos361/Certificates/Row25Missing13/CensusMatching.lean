module

public import Erdos361.Certificates.Row25Missing13.CensusChecker
public import Erdos361.Certificates.Row25Missing13.Rows
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Erdos361.Certificates.Kernel
import Erdos361.UpperBound.Rows.Row0.HallWidth
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Width bounds from site counts and rectangle caps on the moving row

Both tests are made at the two ends of the row. The bound they give is affine in the cutoff,
so it holds on the whole row.
-/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.Row25Missing13.CensusKernel

variable {s : ℝ}

/-- The width sum is bounded when the site bound holds at an upper bound on the rank. -/
theorem siteOK_sound {G : Type} [AddCommGroup G] [DecidableEq G] {A : Finset G} {b : G}
    {e R : ℕ} {a : ℝ} {w : G → ℝ} (hlo : 41 / 180 ≤ s) (hhi : s ≤ 47 / 200)
    (hw : WidthsHold s A b a w) (ha : minimum ≤ a) (hr : A.card ≤ R)
    (hc : siteOK e R = true) : ∑ x ∈ A, w x ≤ e * bound s := by
  simp only [siteOK, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq] at hc
  have hcap : ∀ x ∈ A, w x ≤ s - 1 / 40 := by
    intro x hx
    have hs := hw.site x hx
    unfold minimum at ha
    linarith
  have hsum := Finset.sum_le_sum hcap
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hR : (A.card : ℝ) ≤ R := by exact_mod_cast hr
  have hlow : (73 : ℝ) * R ≤ 12 * (e : ℝ) := by exact_mod_cast hc.1
  have hhigh : (42 : ℝ) * R ≤ 7 * (e : ℝ) := by exact_mod_cast hc.2
  have hend := nonneg_of_ends (p := (R : ℝ) / 40 - e / 52) (q := 3 * e / 13 - R) hlo hhi
    (by linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hR (show 0 ≤ s - 1 / 40 by linarith)
  unfold bound
  linarith

/-- A rectangle cap at an upper rank estimate suffices for the required width bound. -/
theorem rectCap_sound {G : Type} [AddCommGroup G] [DecidableEq G] {A : Finset G} {b : G}
    {e R : ℕ} {a : ℝ} {w : G → ℝ} (hlo : 41 / 180 ≤ s) (hhi : s ≤ 47 / 200)
    (hw : WidthsHold s A b a w) (ha : minimum ≤ a) (hr : A.card ≤ R) (hRe : R ≤ e)
    (hcap : ∀ X Y : Finset G, X ⊆ A → Y ⊆ A → X + Y ⊆ A → X.card + Y.card ≤ rectCap e R) :
    ∑ x ∈ A, w x ≤ e * bound s := by
  let C := rectCap e R
  have hrC : A.card ≤ C := by
    simpa [C] using hcap A ∅ Finset.Subset.rfl (Finset.empty_subset _) (by simp)
  have hsite : ∀ x ∈ A, w x ≤ s - minimum := fun x hx => (hw.site x hx).trans (by linarith)
  have hedge (x : G) (hx : x ∈ A) (y : G) (hy : y ∈ A) (hn : x + y ∉ A) :
      w x + w y ≤ s := by
    simpa [hw.offSupport _ hn] using hw.translation x hx y hy
  have hmatch := Erdos361.Row0.hall_width (C := A) (d := C - A.card) (a := minimum) (s := s)
    (by norm_num [minimum]; linarith)
    (by intro X Y hX hY hXY; rw [Nat.add_sub_of_le hrC]; exact hcap X Y hX hY hXY) hsite hedge
  have hlow : C * 32 + 9 * R ≤ 12 * e := by
    have hdiv : C * 32 ≤ 12 * e - 9 * R :=
      (Nat.mul_le_mul_right 32 (min_le_left _ _)).trans (by
        simpa only [nat_div, Nat.sub_eq, Nat.mul_eq] using
          Nat.div_mul_le_self (12 * e - 9 * R) 32)
    omega
  have hhigh : C * 37 + 10 * R ≤ 14 * e := by
    have hdiv : C * 37 ≤ 14 * e - 10 * R :=
      (Nat.mul_le_mul_right 37 (min_le_right _ _)).trans (by
        simpa only [nat_div, Nat.sub_eq, Nat.mul_eq] using
          Nat.div_mul_le_self (14 * e - 10 * R) 37)
    omega
  have hlow' : (C : ℝ) * 32 + 9 * R ≤ 12 * (e : ℝ) := by exact_mod_cast hlow
  have hhigh' : (C : ℝ) * 37 + 10 * R ≤ 14 * (e : ℝ) := by exact_mod_cast hhigh
  have hend := nonneg_of_ends (p := (C : ℝ) / 20 - R / 20 - e / 26) (q := 6 * e / 13 - C)
    hlo hhi (by linarith) (by linarith)
  have hR : (A.card : ℝ) ≤ R := by exact_mod_cast hr
  norm_num [minimum, Nat.cast_sub hrC] at hmatch
  unfold bound
  linarith

end Erdos361.Certificates.Row25Missing13.CensusKernel
