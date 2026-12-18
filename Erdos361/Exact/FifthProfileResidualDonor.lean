module

public import Erdos361.Exact.FifthProfileResidualDonorRows
import Erdos361.Exact.FifthProfileResidualDonorLev
import Erdos361.Exact.FifthProfileResidualDonorMixed
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Short prefixes at equality on the fifth band

Each mixed-word alternative forces a positive amount of mass near
the minimum. The translated Lev tests exclude this much mass in
both the two-row and three-row ranges.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Below the claimed mass floor, the fixed-order cost is minimized
at one of the two endpoints. The sign of the slope is determined by
comparing the period with five terminal widths. -/
private theorem fifth_donor_floor {a X Y W T : ℝ} (ha : 0 < a) (hw : 0 < W)
    (hy : 0 ≤ Y) (ht : T ≤ X + Y)
    (hc : 5 * (X / a) + Y / W ≤ 8 / 7 ∨ 10 * (X / a) + Y / W ≤ 3 / 2 ∨ 5 * X + Y ≤ a)
    (h₀ : 6 / 5 * a ≤ 5 * T) (h₁ : 7 / 8 * a ≤ 5 * (T - (5 * T - a) / 4))
    (h₂ : 5 / 16 * W ≤ (5 * T - a) / 4) :
    (5 * T - a) / 4 ≤ Y := by
  set F := (5 * T - a) / 4
  by_contra! hp
  have hx : 7 / 8 ≤ 5 * (X / a) := by
    rw [← mul_div_assoc, le_div_iff₀ ha]
    linarith only [h₁, hp, ht]
  rcases hc with hc | hc | hc
  · rcases le_total (5 * W) a with h | h
    · have hcost : 5 * (Y / a) ≤ Y / W := by
        rw [← mul_div_assoc, div_le_div_iff₀ ha hw]
        linarith only [mul_le_mul_of_nonneg_left h hy]
      have hmin : 6 / 5 ≤ 5 * ((X + Y) / a) := by
        rw [← mul_div_assoc, le_div_iff₀ ha]
        linarith only [h₀, ht]
      rw [add_div] at hmin
      linarith only [hc, hcost, hmin]
    · have hcost : (F - Y) / W ≤ 5 * ((F - Y) / a) := by
        rw [← mul_div_assoc, div_le_div_iff₀ hw ha]
        linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hp.le)]
      have hmin : 7 / 8 ≤ 5 * ((X - (F - Y)) / a) := by
        rw [← mul_div_assoc, le_div_iff₀ ha]
        linarith only [h₁, ht]
      have hy' : 5 / 16 ≤ F / W := (le_div_iff₀ hw).mpr h₂
      rw [sub_div] at hcost hmin
      linarith only [hc, hcost, hmin, hy']
  · linarith only [hc, hx, div_nonneg hy hw.le]
  · unfold F at hp
    linarith only [hc, ht, hp]

/-- The six residual donor cells and the common endpoint are all
strict at the join. -/
theorem fifth_profile_residual_donor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : FifthProfileData U S P a s) (hlarge : FifthLargeTop U S)
    (ha : 5 / 84 ≤ a ∧ a ≤ 1 / 16 ∨ 5 / 63 ≤ a ∧ a ≤ 2 / 21) : False := by
  apply fifth_profile_residual_donor_lev D
  rcases ha with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hmid := fifth_donor_middle D hlarge ha hb
    have h := fifth_donor_mixed D hlarge (by linarith) 2 (by decide)
      (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
    norm_num at h
    refine Or.inl ⟨ha, hb, fifth_donor_floor (by linarith) (by linarith)
      (Shared.profile_nonneg D.hP.toIsProfile _) (by linarith [D.hj]) h
      (by linarith) (by linarith) (by linarith)⟩
  · rcases hb.eq_or_lt with he | hu
    · exact (fifth_donor_endpoint D hlarge he).elim
    have h := fifth_donor_mixed D hlarge (by linarith) 1 (by decide)
      (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
    norm_num at h
    refine Or.inr ⟨ha, hb, fifth_donor_floor (by linarith) (by linarith)
      (Shared.profile_nonneg D.hP.toIsProfile _) (by linarith [D.hj]) h
      (by linarith) (by linarith) (by linarith)⟩

end Erdos361.Reciprocal
