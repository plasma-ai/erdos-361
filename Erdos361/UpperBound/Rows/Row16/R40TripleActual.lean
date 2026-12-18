module

public import Erdos361.UpperBound.Rows.Row16.R40Triple
import Erdos361.UpperBound.General.Fibers
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith

/-! # Exceptional R40 triple windows at moving integer cutoffs -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Row16

open Shared

/-- Two occupied fibers in a dense projected window fill their doubled label above twice
an upper bound on the window cutoff. Only the actual period must be positive. -/
theorem r40_denseWindow_tails_atCutoffs {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {y T : ℕ → ℕ} {u : ℝ} {e : ℕ} {C : Finset (ZMod e)}
    (he : 0 < e) (hy : ∀ᶠ n in U, 0 < y n ∧ y n ∈ S n)
    (hT : ∀ᶠ n in U, (T n : ℝ) ≤ u * n)
    (hraw : ∀ᶠ n in U, e ∣ y n ∧
      ((rowResidues (S n) (y n) (T n)).image (ZMod.cast : ZMod (y n) → ZMod e)) = C ∧
      ((C.card : ℝ) - 1 / 4) * y n < (e : ℝ) * (rowResidues (S n) (y n) (T n)).card) :
    ∀ r ∈ C + C, LabelTail U S e r (2 * u) := by
  intro r hr ε hε
  obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hr
  filter_upwards [hy, hT, hraw] with n hyn hTn hQ
  intro z hz hzheight
  obtain ⟨hdvd, hproj, hdense⟩ := hQ
  have hholes := r40_denseWindow_holes_lt he hyn.2 hyn.1 hdvd hproj hdense hp hq
  have hp' := Shared.card_windowFiber_le_div (S := S n) he hdvd (T n) p
  have hq' := Shared.card_windowFiber_le_div (S := S n) he hdvd (T n) q
  change 2 * ((y n / e - (windowFiber (S n) (y n) e (T n) p).card) +
    (y n / e - (windowFiber (S n) (y n) e (T n) q).card)) < y n / e at hholes
  have hsum : y n / e < (windowFiber (S n) (y n) e (T n) p).card +
      (windowFiber (S n) (y n) e (T n) q).card := by omega
  have heps : 0 ≤ ε * (n : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg n)
  have hyR : (0 : ℝ) < y n := Nat.cast_pos.mpr hyn.1
  have hbudget : (T n : ℝ) + T n < (z : ℝ) + y n := by
    nlinarith only [hTn, hzheight, heps, hyR]
  exact mem_of_halfFull_windowFibers hyn.2 hyn.1 he hdvd hsum hz (by exact_mod_cast hbudget)

/-- A strict excess in the budgeted actual triple window produces a stable exceptional
support and doubled tails by twice the uniform cutoff bound. -/
theorem r40_triple_tail_atCutoffs {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a u : ℝ} {T : ℕ → ℕ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hT : ∀ᶠ n in U, (T n : ℝ) ≤ u * n)
    (hbudget : ∀ᶠ n in U, 3 * T n + 1 ≤ n + leastPositive (S n))
    (hex : ∀ᶠ n in U, pureRate 3 * (leastPositive (S n) : ℝ) <
      (rowResidues (S n) (leastPositive (S n)) (T n)).card) :
    ∃ (e : ℕ) (C : Finset (ZMod e)), e ∈ tripleOrders ∧ C.card = (e + 1) / 3 ∧ 0 ∈ C ∧
      e - (e + 1) / 3 ≤ (C + C).card ∧
      (∀ᶠ n : ℕ in U, (n : ZMod e) ∉ (3 : ℕ) • C) ∧
      ∀ c ∈ C + C, LabelTail U S e c (2 * u) := by
  obtain ⟨e, C, he, hsize, hz, hcard, hC⟩ := r40_triple_quotient_atCutoffs hS hP.omits hbudget hex
  obtain ⟨_, Q, _⟩ := hC.exists
  refine ⟨e, C, he, hsize, hz, hcard, hC.mono (fun _ h => h.1.omits), ?_⟩
  have hx : ∀ᶠ n in U, 0 < leastPositive (S n) ∧ leastPositive (S n) ∈ S n :=
    hS.mono fun _ h => ⟨h.2, Row2.leastPositive_mem h.2⟩
  exact r40_denseWindow_tails_atCutoffs Q.order_pos hx hT
    (hC.mono fun _ h => ⟨h.1.order_dvd, h.1.projection, h.2⟩)

end Erdos361.Row16
