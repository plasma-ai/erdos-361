module

public import Erdos361.Certificates.Row24Signed.Cover
public import Erdos361.Certificates.Row24Signed.X7Geometry
public import Erdos361.UpperBound.Rows.Row24.PackingDonor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 24: the low step-four corridor -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def Line.valRat (line : Line) (s : ℚ) : ℚ := line.1 + line.2 * s

def Line.leOn (lo hi : ℚ) (f g : Line) : Bool :=
  decide (f.valRat lo ≤ g.valRat lo ∧ f.valRat hi ≤ g.valRat hi)

/-- Comparison of two affine lines on a closed interval. -/
theorem Line.leOn_sound {lo hi : ℚ} {f g : Line} (h : Line.leOn lo hi f g = true)
    {s : ℝ} (hlo : (lo : ℝ) ≤ s) (hhi : s ≤ (hi : ℝ)) : f.val s ≤ g.val s := by
  simp only [Line.leOn, decide_eq_true_eq] at h
  have h₀ : f.val lo ≤ g.val lo := by
    simp only [Line.val]
    simpa only [Line.valRat, Rat.cast_add, Rat.cast_mul] using (Rat.cast_le (K := ℝ)).mpr h.1
  have h₁ : f.val hi ≤ g.val hi := by
    simp only [Line.val]
    simpa only [Line.valRat, Rat.cast_add, Rat.cast_mul] using (Rat.cast_le (K := ℝ)).mpr h.2
  simp only [Line.val] at h₀ h₁ ⊢
  by_cases hm : (f.2 : ℝ) ≤ g.2
  · nlinarith only [h₀, mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hlo)]
  · nlinarith only [h₁, mul_nonneg (sub_nonneg.mpr (le_of_not_ge hm)) (sub_nonneg.mpr hhi)]

def lowStepFourCells : List Cell := x7ReduceCells.take 17

def stepFourLine : Line := (-43 / 264, 20 / 33)

theorem lowStepFourCells_ok :
    lowStepFourCells.all (fun c => Line.leOn c.sLo c.sHi c.upper stepFourLine) = true := by
  decide +kernel

end Erdos361.Certificates.Row24Signed

open Filter

namespace Erdos361.Row24

open Shared Certificates.Row24Signed

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The eightfold block of any step-four, parameter-one donor straddles the target at this gate. -/
theorem lowStepFour_false (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs : s ≤ 4 / 9) (hgate : 1 ≤ 32 * ((5 * s - 1) / 11 - a) + 8 * a)
    (D : A10.PrefixDonor U S P a (s - 3 * a)) (hd : D.d = 4) (hk : D.k = 1)
    (hp : 0 < P (s - 3 * a)) (hfloor : (5 * s - 1) / 11 - a < P (s - 3 * a)) : False := by
  have hwidth := D.span
  have hroom := D.b_le
  have hL : D.left 8 < 1 := by
    norm_num [A10.PrefixDonor.left, hd, hk]
    linarith
  have hR : 1 < D.right 8 := by
    norm_num [A10.PrefixDonor.right, hd, hk]
    norm_num [hd, hk] at hwidth
    linarith
  have hdvd : D.d ∣ 420 := by rw [hd]; decide
  have hdvd8 : D.d ∣ 8 := by rw [hd]; decide
  have htarget : ∀ᶠ n : ℕ in U, (n : ZMod D.d) = 8 * D.r := by
    filter_upwards [h420] with n hn
    have h8 : (8 : ZMod D.d) = 0 := (ZMod.natCast_eq_zero_iff 8 D.d).mpr hdvd8
    rw [h8, zero_mul]
    exact (ZMod.natCast_eq_zero_iff n D.d).mpr (hdvd.trans hn)
  exact D.no_straddle hP (by simp [hk]) htarget ⟨hL, hR⟩

/-- The low X7 trapezoids exclude all step-four donors of parameter one. -/
theorem lowStepFour_false_on_cells (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs : s ≤ 4 / 9) (D : A10.PrefixDonor U S P a (s - 3 * a)) (hd : D.d = 4) (hk : D.k = 1)
    (hp : 0 < P (s - 3 * a)) (hfloor : (5 * s - 1) / 11 - a < P (s - 3 * a))
    (hcell : ∃ c ∈ lowStepFourCells, c.Mem a s) : False := by
  obtain ⟨c, hc, hm⟩ := hcell
  have hline := Line.leOn_sound (List.all_eq_true.mp lowStepFourCells_ok c hc) hm.1 hm.2.1
  have hgate := hm.2.2.2.trans hline
  norm_num [stepFourLine, Line.val] at hgate
  exact lowStepFour_false hP h420 hs (by linarith) D hd hk hp hfloor

end Erdos361.Row24
