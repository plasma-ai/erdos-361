module

public import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Physical widths for the finite R40 triple supports -/

@[expose] public section

open Filter
open scoped BigOperators Pointwise

namespace Erdos361.Row16

/-- A label whose `h`-fold multiple has a complementary doubled tail can
contribute at most this width. A zero hitting length records no available hit. -/
noncomputable def r40TripleWidth (u : ℝ) (h : ℕ) : ℝ :=
  max 0 (u - (1 - 2 * u) / (h : ℝ))

/-- When the triple support is the full complement of the reflected doubled
support, all positive-mass labels lie in it. Repeated words and physical packing
bound their widths by the certified hitting lengths. -/
theorem r40_triple_profile_le_widths {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s u : ℝ} {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)} (hP : StandingProfile U S P a)
    (he : 0 < e) (hs : 0 ≤ s) (hsu : s ≤ u) (hu : 3 * u < 1)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hC : ∀ r : ZMod e, r ∉ C → b - r ∈ C + C)
    (htail : ∀ r ∈ C + C, LabelTail U S e r (2 * u))
    (hitLength : ZMod e → ℕ)
    (hword : ∀ r ∈ C, 0 < hitLength r → b - hitLength r • r ∈ C + C) :
    (e : ℝ) * P s ≤ ∑ r ∈ C, r40TripleWidth u (hitLength r) := by
  classical
  let _ : NeZero e := ⟨he.ne'⟩
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs e
  have hu₀ := hs.trans hsu
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have houtside (r : ZMod e) (hr : r ∉ C) : μ r = 0 := by
    apply le_antisymm _ (labelMass_nonneg hL r)
    by_contra! hμ
    have htail' : LabelTail U S e (b - (1 : ℕ) • r) (2 * u) := by
      simpa only [one_nsmul] using htail _ (hC r hr)
    have hc := labelLeastRow hP hL hb hμ (by positivity) htail'
    norm_num only [Nat.cast_one, one_mul] at hc
    have hpack := (labelPacking he hP hs hL hμ).1
    linarith only [hc, hpack, hμ, hsu, hu]
  have hwidth (r : ZMod e) (hr : r ∈ C) : μ r ≤ r40TripleWidth u (hitLength r) := by
    unfold r40TripleWidth
    by_cases hμ : 0 < μ r
    · have hpack := labelPacking he hP hs hL hμ
      by_cases h : 0 < hitLength r
      · have hcost := labelLeastRow hP hL hb hμ (by positivity) (htail _ (hword r hr h))
        have hcost' : (1 - 2 * u) / (hitLength r : ℝ) ≤ lam r :=
          (div_le_iff₀ (Nat.cast_pos.mpr h)).mpr (by simpa only [mul_comm] using hcost)
        exact le_max_of_le_right (by linarith only [hcost', hpack.1, hsu])
      · rw [Nat.eq_zero_of_not_pos h, Nat.cast_zero, div_zero, sub_zero]
        exact le_max_of_le_right (by linarith only [hpack.1, hpack.2, ha, hsu])
    · exact (le_of_not_gt hμ).trans (le_max_left _ _)
  rw [← sum_labelMass hP.toIsProfile hL,
    ← Finset.sum_subset (Finset.subset_univ C) (fun r _ hr => houtside r hr)]
  exact Finset.sum_le_sum hwidth

end Erdos361.Row16
