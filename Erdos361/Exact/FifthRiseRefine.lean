module

public import Erdos361.Exact.FifthRiseLevData
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row4.Donor
import Erdos361.UpperBound.Rows.Row4.LargeTripleStepOneRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Doubles and reflections of the step-one prefix on the rise to two fifths -/

@[expose] public section

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a r s b : ℝ} {j : ℕ}

/-- The double of the prefix lies between twice its two endpoints. -/
theorem fifth_rise_double (D : FifthRiseData U S P a r s)
    (L : FifthRiseLev U S P a r (r - 2 * a) b 1 j) (hp : 0 < P (r - 2 * a)) :
    min (3 * P (r - 2 * a)) (P (r - 2 * a) + (b - a)) ≤ P (2 * b) - P (2 * a) := by
  obtain ⟨_, y, hb, hspan, hev, -⟩ := L.hblock
  have ht := D.ha.le.trans (L.hab.trans L.hbt)
  simpa only [Nat.cast_one, div_one] using Row4.donorDouble D.hP ht hp (d := 1) le_rfl
    hb hspan (hev.mono fun _ hn => ⟨hn.2.2.2.1, hn.1, hn.2.2.2.2⟩)
    (hev.mono fun _ hn => hn.2.2.1)

/-- Inside the reflected interval the deficit of the sum bounds the mass.
Outside it, count the remaining sites on each side. -/
theorem fifth_rise_reflect (D : FifthRiseData U S P a r s)
    (L : FifthRiseLev U S P a r (r - 2 * a) b 1 j) (hp : 0 < P (r - 2 * a))
    {h : ℕ} (hh : j ≤ h) (t u : ℝ) :
    P t - P u ≤ max 0 (1 - h * b - u) + max 0 (t + h * a - 1) + j * (b - a) -
      ((j * (j + 1) / 2 : ℕ) : ℝ) * P (r - 2 * a) := by
  obtain ⟨_, y, hb, hspan, hev, -⟩ := L.hblock
  have hmid := Row4.profile_sub_le_of_stepOne_reflection_affine D.hP hp hb hspan
    (hev.mono fun _ hn => ⟨hn.1, hn.2.2⟩) hh (by simpa using L.hpack)
    (by simpa using L.hwidth) le_rfl le_rfl
  have hl := profile_sub_le_max D.hP.toIsProfile u (1 - h * b)
  have hr := profile_sub_le_max D.hP.toIsProfile (1 - h * a) t
  rw [show t - (1 - h * a) = t + h * a - 1 by linarith] at hr
  linarith only [hl, hmid, hr]

/-- For parameter one, f copies of any site inside the scaled reflection
would have a complement in the filled interval. -/
theorem fifth_rise_block (D : FifthRiseData U S P a r s)
    (L : FifthRiseLev U S P a r (r - 2 * a) b 1 1) (_hp : 0 < P (r - 2 * a))
    {h f : ℕ} (hh : 2 ≤ h) (hf : 0 < f) (t u : ℝ) :
    P t - P u ≤ max 0 ((1 - (h * a + (h - 2 : ℝ) * (b - a) + 2 * P (r - 2 * a))) / f - u) +
      max 0 (t - (1 - (h * a + 2 * (b - a) - 2 * P (r - 2 * a))) / f) := by
  obtain ⟨_, _, -, -, -, hfill⟩ := L.hblock
  specialize hfill h hh
  have hpack := L.hpack
  norm_num at hfill hpack
  let A := h * a + 2 * (b - a) - 2 * P (r - 2 * a)
  let Z := h * a + (h - 2 : ℝ) * (b - a) + 2 * P (r - 2 * a)
  have hA : 0 ≤ A := by
    unfold A
    linarith only [hpack, mul_nonneg (Nat.cast_nonneg h) D.ha.le]
  have hf' : (0 : ℝ) < f := Nat.cast_pos.mpr hf
  have hmid : P ((1 - A) / f) ≤ P ((1 - Z) / f) := by
    refine Row4.profile_le_of_unitBlock (A := A) (Z := Z) D.hP ?_ hf ?_ ?_ ?_
    · intro lo hi hlo hhi
      exact (hfill lo hi hlo hhi).mono fun _ hn z => hn z (Subsingleton.elim _ _)
    · exact (mul_div_cancel₀ _ hf'.ne').symm.le
    · exact (mul_div_cancel₀ _ hf'.ne').le
    · exact (mul_div_cancel₀ _ hf'.ne').le.trans (sub_le_self _ hA)
  have hl := profile_sub_le_max D.hP.toIsProfile u ((1 - Z) / f)
  have hr := profile_sub_le_max D.hP.toIsProfile ((1 - A) / f) t
  linarith only [hl, hmid, hr]

end Erdos361.Reciprocal
