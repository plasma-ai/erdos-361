module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.Certificates.Row16R40Cells.TinyData
import Erdos361.UpperBound.Rows.Row16.R40Large
import Erdos361.UpperBound.Rows.Row16.R40Positive
import Erdos361.UpperBound.Rows.Row16.R40PrefixAdmissions
import Erdos361.UpperBound.Rows.Row16.R40PureUniform
import Erdos361.UpperBound.Rows.Row16.R40Tiny
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The R40 cutoff strip in Row 16 -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row16

open Certificates (NQ)
open Certificates.Row16R40Cells
open Certificates.Row16R40Triples (blocks knots)

private theorem r40_left_of_block {l u : NQ} (hb : (l, u) ∈ blocks knots) : 31 / 120 ≤ (l.val : ℝ) := by
  have ho : (blocks knots).all (fun b => (NQ.ofFrac 31 120).le b.1) = true := by decide +kernel
  have h := (NQ.le_iff _ _).mp (List.all_eq_true.mp ho _ hb)
  have hR := (Rat.cast_le (K := ℝ)).mpr h
  simpa [NQ.val_ofFrac (d := 120) 31 (by decide)] using hR

/-- The R40 bound at positive minima between one thousandth and half the cutoff. -/
theorem r40_positive_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {s a : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 31 / 120 ≤ s) (hs₁ : s ≤ 8 / 29) (ha : 1 / 1000 ≤ a) (has : a ≤ s / 2) :
    P s ≤ (2 * s - 1 / 6) / 7 := by
  by_contra! hex
  have h60 := hS.mono fun _ hn => hn.1
  refine hex.not_ge (r40_positive_profile hP h60 hs₀ hs₁ ha has ?_ ?_)
  · intro sel hsel
    rcases hsel.acceptedPrefix with ⟨hp, hz⟩ | hr
    · rw [hp, hz, Shared.profile_of_nonpos hP.toIsProfile le_rfl]
    · exact r40_prefix_le_of_record hP h60 hs₀ sel.cutoffUpper hex hr
  · intro sel hsel h t hh₀ hh₁ ht htu hbud
    apply r40_pure_window_le_of_uniform hP (by linarith) ht htu (by omega) hbud
    have hh := r40_pure_uniform_cap_of_excess hP hS hsel.block (r40_left_of_block hsel.block)
      sel.cutoffLower sel.cutoffUpper sel.upperBound hex
    exact hh.mono fun n hn T hT hB => hn h T hh₀ hh₁ hT hB

/-- The R40 bound in the tiny-period range, including limiting scale zero. -/
theorem r40_tiny_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {s a : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 31 / 120 ≤ s) (hs₁ : s ≤ 8 / 29) (ha : a ≤ 1 / 1000) :
    P s ≤ (2 * s - 1 / 6) / 7 := by
  by_contra! hex
  obtain ⟨sel⟩ := tiny_cell_cover hs₀ hs₁
  have hfinite : R40TinyUniform (U := U) S sel.upper.val :=
    r40_pure_uniform_cap_of_excess hP hS sel.block (r40_left_of_block sel.block)
      sel.cutoffLower sel.cutoffUpper sel.upperBound hex
  have hPrefix := r40_prefix_le_of_record hP (hS.mono fun _ hn => hn.1) hs₀ sel.cutoffUpper hex
    sel.bounds.acceptedPrefix
  have hp : (0 : ℝ) ≤ sel.cell.p.val := Rat.cast_nonneg.mpr (NQ.val_nonneg _)
  have hTiny := r40_tiny_bound hP hS (by linarith) sel.cutoffUpper (by linarith [sel.upperBound]) ha hfinite
    hp hPrefix sel.bounds.shift_pos sel.bounds.shift_order sel.bounds.shift_upper rfl sel.bounds.period_pos
    sel.bounds.shift_overlap sel.bounds.gates
  unfold ramp at hTiny
  linarith only [hTiny, sel.cutoffLower, hex]

/-- Every limiting minimum in the R40 cutoff strip satisfies the benchmark. -/
theorem r40_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {s a : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 31 / 120 ≤ s) (hs₁ : s ≤ 8 / 29) (has : a ≤ s) : P s ≤ (2 * s - 1 / 6) / 7 := by
  by_cases ht : a ≤ 1 / 1000
  · exact r40_tiny_le hP hS hs₀ hs₁ ht
  by_cases hm : a ≤ s / 2
  · exact r40_positive_le hP hS hs₀ hs₁ (le_of_not_ge ht) hm
  · exact r40_large_profile hP hS hs₀ hs₁ (le_of_not_ge hm) has

/-- The full R40 cutoff band of Row 16 has its advertised scale-restricted prefix bound. -/
theorem r40_scaled {s : ℝ} (hs₀ : 31 / 120 ≤ s) (hs₁ : s ≤ 8 / 29) :
    ScaledPrefixBound 60 s ((2 * s - 1 / 6) / 7) 0 s := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ _ has hex
  exact hex.not_ge (r40_profile hP hS hs₀ hs₁ has)

end Erdos361.Row16
