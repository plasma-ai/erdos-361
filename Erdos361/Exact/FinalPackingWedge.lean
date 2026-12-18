module

public import Erdos361.UpperBound.Rows.Row24.PackingPrefix
public import Erdos361.Certificates.Row24Signed.X7Geometry
public import Erdos361.Certificates.Row24Signed.Cover
import Erdos361.UpperBound.Rows.Row24.LowStepFour
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The six remaining donor types on the X7 wedge

The upper edges of all 36 cells lie below two lines, with a possible
tie only at the excluded right endpoint. The lines prevent the unit
donors from placing the target between consecutive Lev intervals.
For both types with step times parameter four, the eighth interval
already contains the target.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row24 Certificates.Row24Signed

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

private def wedgeBelow (g : Line) (c : Cell) : Bool :=
  decide (c.upper.valRat c.sLo < g.valRat c.sLo ∧ c.upper.valRat c.sHi ≤ g.valRat c.sHi ∧
    (c.upper.valRat c.sHi < g.valRat c.sHi ∨ c.sHi = 4 / 9))

private theorem wedgeBelow_sound {g : Line} {c : Cell} (h : wedgeBelow g c = true)
    (hm : c.Mem a s) (hs : s < 4 / 9) : a < g.val s := by
  simp only [wedgeBelow, decide_eq_true_eq] at h
  refine hm.2.2.2.trans_lt ?_
  simp only [Line.val]
  rcases le_or_gt (c.upper.2 : ℝ) g.2 with hsl | hsl
  · have h₀ := (Rat.cast_lt (K := ℝ)).mpr h.1
    simp only [Line.valRat, Rat.cast_add, Rat.cast_mul] at h₀
    linarith only [h₀, mul_nonneg (sub_nonneg.mpr hsl) (sub_nonneg.mpr hm.1)]
  · rcases h.2.2 with ht | ht
    · have h₁ := (Rat.cast_lt (K := ℝ)).mpr ht
      simp only [Line.valRat, Rat.cast_add, Rat.cast_mul] at h₁
      linarith only [h₁, mul_nonneg (sub_nonneg.mpr hsl.le) (sub_nonneg.mpr hm.2.1)]
    · have h₁ := (Rat.cast_le (K := ℝ)).mpr h.2.1
      simp only [Line.valRat, Rat.cast_add, Rat.cast_mul] at h₁
      have hs' : s < (c.sHi : ℝ) := by rw [ht]; push_cast; exact hs
      linarith only [h₁, mul_pos (sub_pos.mpr hsl) (sub_pos.mpr hs')]

set_option maxHeartbeats 2000000 in
private theorem wedge_edges :
    x7WedgeCells.all (fun c =>
      wedgeBelow (37 / 770, 9 / 77) c && wedgeBelow (-70 / 363, 80 / 121) c) = true := by
  decide +kernel

/-- Arity eight, nine or ten excludes each surviving donor in the wedge. -/
theorem final_packing_wedge (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s < 4 / 9) (hsli : (4 * s - 1) / 8 < a)
    (hw : ∃ c ∈ x7WedgeCells, c.Mem a s) (D : PackingPrefix U S P a (s - 3 * a))
    (hf : (5 * s - 1) / 11 - a ≤ P (s - 3 * a))
    (hsurv : (D.d = 1 ∧ D.k = 1) ∨ (D.d = 1 ∧ D.k = 3) ∨ (D.d = 1 ∧ D.k = 4) ∨
      (D.d = 4 ∧ D.k = 1 ∧ D.r ≠ 0)) : False := by
  obtain ⟨c, hc, hm⟩ := hw
  have he := Bool.and_eq_true_iff.mp (List.all_eq_true.mp wedge_edges c hc)
  have h₁ := wedgeBelow_sound he.1 hm hs₁
  have h₃ := wedgeBelow_sound he.2 hm hs₁
  norm_num [Line.val] at h₁ h₃
  have hd : D.d ∣ 420 := by
    rcases hsurv with h | h | h | h <;> rw [h.1] <;> decide
  have hblock (h : ℕ) (hh : 2 * D.k ≤ h) (hdh : D.d ∣ h) :
      D.left h < 1 → D.right h ≤ 1 := fun hL => le_of_not_gt fun hR =>
    D.toPrefixDonor.no_straddle_of_dvd hP hh hdh (h420.mono fun _ hn => hd.trans hn) ⟨hL, hR⟩
  have hspan := D.span
  have hwidth := D.span_hi
  have htop := D.b_le
  rcases hsurv with ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk, -⟩
  · have h₉ := hblock 9 (by simp [hk]) (by simp [hd])
    have h₁₀ := hblock 10 (by simp [hk]) (by simp [hd])
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at hspan hwidth h₉ h₁₀
    have hR := h₉ (by linarith)
    linarith [h₁₀ (by linarith)]
  · have h₈ := hblock 8 (by simp [hk]) (by simp [hd])
    have h₉ := hblock 9 (by simp [hk]) (by simp [hd])
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at hspan hwidth h₈ h₉
    have hR := h₈ (by linarith)
    linarith [h₉ (by linarith)]
  all_goals
    have h₈ := hblock 8 (by norm_num [hk]) (by norm_num [hd])
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at hspan hwidth h₈
    linarith [h₈ (by linarith)]

end Erdos361.Reciprocal
