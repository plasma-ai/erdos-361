module

public import Erdos361.UpperBound.Outer.LowBands.Packing
public import Erdos361.UpperBound.Outer.LowBands.SpanDense
import Mathlib.Tactic.Linarith

/-! # Packing rows from a known label span

The translated Lev interval applies to labels that are dense in an available span.
A word reaching the target beside that interval gives a packing row once the
interval is wider than the least positive element.
-/

@[expose] public section

open Filter

namespace Erdos361

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ} {d : ℕ}
  {μ lam : ZMod d → ℝ} {A : Finset (ZMod d)} {b : ZMod d}

/-- A translated Lev tail at a label dense in its span yields a packing row for the
copies of that label together with the remaining word. -/
theorem spanDensePackingLevRow_of_profile (hP : StandingProfile U S P a)
    (hd : 0 < d) (ht : 0 ≤ t) (hdvd : ∀ᶠ n in U, d ∣ leastPositive (S n))
    (hL : LabelProfile U S t d μ lam) (hA : ∀ᶠ n in U, rowResidues (S n) d ⌊t * n⌋₊ = A)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = b) {i : ZMod d} (hμ : 0 < μ i)
    {W : ℝ} (hspan : t - lam i ≤ W) (hdense : W < 2 * μ i) {h : ℕ} (hh : 2 ≤ h)
    (hwide : ∀ w : ℝ, μ i ≤ w → w ≤ W → a < ((h : ℝ) - 4) * w + 4 * μ i)
    (v : List (ZMod d)) (hv : ∀ r ∈ v, r ∈ A) (hsum : h • i + v.sum = b) :
    h * μ i + (v.map μ).sum + 1 ≤ (h + v.length) * t := by
  have hi : i ∈ A := by
    by_contra h
    have := labelMass_eq_zero_of_notMem hL hA h
    linarith
  obtain ⟨-, hpack, hκ⟩ := occupied_labelCost hP hd ht hL hA hi
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  by_contra! hlt
  set δ := (h * μ i + (v.map μ).sum + 1 - (h + v.length) * t) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have htail := spanDense_labelTail_of_width hP hd ht hdvd hL hμ hspan hdense hh hwide hδ
  have hC : 0 ≤ ((h : ℝ) - 2) * labelCostScale t μ lam i + 2 * (t - μ i) + δ :=
    add_nonneg (add_nonneg (mul_nonneg (by linarith) hκ) (by linarith)) hδ.le
  have hrow := shiftedRows_of_labelTail hP hd ht hL hA hb hC htail v hv hsum
  have hmul : ((h : ℝ) - 2) * labelCostScale t μ lam i ≤ ((h : ℝ) - 2) * (t - μ i) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  dsimp [δ] at hrow
  linarith

end Erdos361
