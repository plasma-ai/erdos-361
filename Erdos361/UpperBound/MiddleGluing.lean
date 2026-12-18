module

public import Erdos361.UpperBound.MiddleCertificate
public import Erdos361.UpperBound.MiddleProfile
public import Erdos361.UpperBound.MiddleInverse
import Mathlib.Tactic.Linarith

/-! # Gluing middle upper bounds across cutoffs and divisibility classes -/

@[expose] public section

namespace Erdos361

/-- The normalized upper estimate attached to a point or a closed affine interval. -/
def MiddleRow.Holds (r : MiddleRow) : Prop :=
  ∀ s : ℝ, (r.lo : ℝ) ≤ s → s ≤ (r.hi : ℝ) → MiddleThreshold r.divisor s (r.slope * s + r.bias)

/-- A point row is precisely the upper bound at its one rational cutoff. -/
theorem middleRow_point_iff (d : ℕ) (a v : ℚ) :
    (MiddleRow.mk d a a 0 v).Holds ↔ MiddleThreshold d (a : ℝ) (v : ℝ) := by
  constructor
  · intro h
    simpa using h (a : ℝ) le_rfl le_rfl
  · intro h s hl hu
    have hs : s = (a : ℝ) := le_antisymm hu hl
    subst s
    simpa using h

/-- All endpoints in the middle certificate belong to the stated interval, in increasing order. -/
theorem middleRows_endpoints {r : MiddleRow} (hr : r ∈ middleRows) :
    1/5 ≤ r.lo ∧ r.lo ≤ r.hi ∧ r.hi ≤ 1/2 := by
  have h : ∀ x ∈ middleRows, 1/5 ≤ x.lo ∧ x.lo ≤ x.hi ∧ x.hi ≤ 1/2 := by decide +kernel
  exact h r hr

/-- A row bounds the maximum at every cutoff by clipping to its interval. -/
theorem MiddleRow.Holds.extended {r : MiddleRow} (h : r.Holds) (hord : r.lo ≤ r.hi) (s : ℝ) :
    MiddleThreshold r.divisor s (r.extended s) := by
  let t := min (r.hi : ℝ) (max (r.lo : ℝ) s)
  have hord' : (r.lo : ℝ) ≤ r.hi := by exact_mod_cast hord
  have hrow := h t (le_min hord' (le_max_left ..)) (min_le_left ..)
  apply hrow.transfer
  change (r.slope : ℝ) * t + r.bias + max 0 (s - t) ≤
    (r.slope : ℝ) * t + r.bias + max 0 (s - r.hi)
  by_cases hr : s ≤ r.hi
  · have hst : s ≤ t := le_min hr (le_max_right ..)
    simp only [max_eq_left (sub_nonpos.mpr hst), max_eq_left (sub_nonpos.mpr hr), le_refl]
  · have ht : t = r.hi := min_eq_left ((le_of_not_ge hr).trans (le_max_right ..))
    rw [ht]

/-- A finite cover of gcd classes and cutoffs turns the upper rows into the full table law. -/
theorem middleLeadingTerm_of_row_cover
    (hcover : ∀ (g : ℕ) (s : ℝ), 1/5 ≤ s → s ≤ 1/2 →
      ∃ r ∈ middleRows, r.divisor ∣ g ∧ ∃ d ∈ MiddleScore.all,
        d.Available g ∧ r.extended s ≤ d.value s)
    (hrows : ∀ r ∈ middleRows, r.Holds) : MiddleLeadingTerm := by
  apply middleLeadingTerm_of_upper
  intro s hs hu ε he
  have hg (g : ℕ) (_ : g ∣ 60060) : MiddleThreshold g s (middleCoefficient g s) := by
    obtain ⟨r, hr, hdiv, d, hd, hav, hw⟩ := hcover g s hs hu
    have h := ((hrows r hr).extended (middleRows_endpoints hr).2.1 s).restrict hdiv
    apply h.transfer
    simpa only [sub_self, max_self, add_zero] using hw.trans (value_le_middleCoefficient hd hav s)
  obtain ⟨N, hN⟩ := middleThreshold_glue_60060 (fun g => middleCoefficient g s) hg ε he
  exact ⟨N, fun n hn => by simpa only [middleCoefficient_gcd] using hN n hn⟩

/-- The seven point and twenty interval upper bounds imply the exact middle table. -/
theorem middleLeadingTerm_of_rows (hrows : ∀ r ∈ middleRows, r.Holds) : MiddleLeadingTerm :=
  middleLeadingTerm_of_row_cover (fun _ _ hs hu => middle_certificate hs hu) hrows

/-- Rows that follow directly from the linear inverse bound. -/
def middleInverseRows : List MiddleRow := [
  ⟨1, 1/5, 1/2, 1/2, 0⟩, ⟨2, 1/5, 1/2, 1/3, 0⟩,
  ⟨6, 1/5, 1/3, 1/4, 0⟩, ⟨12, 1/5, 1/4, 1/5, 0⟩]

/-- The remaining conditions after applying four proved inverse rows. -/
def middleAdditionalRows : List MiddleRow := middleRows.filter (· ∉ middleInverseRows)

theorem middleAdditionalRows_length : middleAdditionalRows.length = 23 := by decide +kernel

theorem middleInverseRows_hold {r : MiddleRow} (hr : r ∈ middleInverseRows) : r.Holds := by
  simp only [middleInverseRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals
    intro s hl hu
    norm_num at hl hu ⊢
  · simpa only [div_eq_inv_mul, mul_one] using middleThreshold_one_half hl hu
  · simpa only [div_eq_inv_mul, mul_one] using middleThreshold_two_third hl hu
  · simpa only [div_eq_inv_mul, mul_one] using middleThreshold_six_fourth hl hu
  · simpa only [div_eq_inv_mul, mul_one] using middleThreshold_twelve_fifth hl hu

/-- The four inverse rows may be omitted from the hypotheses. -/
theorem middleRows_hold_of_additional (h : ∀ r ∈ middleAdditionalRows, r.Holds) :
    ∀ r ∈ middleRows, r.Holds := by
  intro r hr
  by_cases hinv : r ∈ middleInverseRows
  · exact middleInverseRows_hold hinv
  · exact h r (List.mem_filter.mpr ⟨hr, by simpa using hinv⟩)

/-- The twenty-three rows outside the four inverse cases suffice for the full middle upper bound. -/
theorem middleLeadingTerm_of_additionalRows (h : ∀ r ∈ middleAdditionalRows, r.Holds) :
    MiddleLeadingTerm := middleLeadingTerm_of_rows (middleRows_hold_of_additional h)

end Erdos361
