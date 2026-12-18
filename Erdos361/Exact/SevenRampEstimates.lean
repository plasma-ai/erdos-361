module

public import Erdos361.Exact.SevenRampData
public import Erdos361.Exact.SevenRampRegions
import Erdos361.UpperBound.Anchors.A7.Main
import Erdos361.UpperBound.Rows.Row14.Donor
import Erdos361.UpperBound.Rows.Row14.DonorLight
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict profile bounds on the order-seven ramp

The donor bound and the triple at twice the minimum give strict
loss below eleven twenty-fourths. The quarter estimate at or
before five twelfths also excludes part of the large-scale range.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Move the donor cutoff strictly to the left of one third plus
the required mass, keeping both donor inequalities valid. -/
theorem seven_ramp_donor (D : SevenRampData U S P a s) (h : RampDonor s a) : False := by
  obtain ⟨ha, hb, ht, hw, hg⟩ := h
  unfold rampMass at ht hw hg
  have hu := D.hu
  have hroom : max (max s (37 / 84)) (max ((13 - 19 * a) / 24) ((7 - 25 * a) / 9)) <
      1 / 3 + (3 * s - 1 / 2) / 7 := by
    simp only [max_lt_iff]
    exact ⟨⟨by linarith, ht⟩, by linarith, by linarith⟩
  obtain ⟨t, hlo, hhi⟩ := exists_between hroom
  simp only [max_lt_iff] at hlo
  obtain ⟨⟨hs, hl⟩, hw', hg'⟩ := hlo
  have hcap := Row14.profile_le_shellAt D.hP (D.hS.mono fun _ hn => hn.1) hl.le
    (by linarith) ha hb (by linarith) (by linarith)
  linarith [D.hm, Shared.profile_monotone D.hP.toIsProfile hs.le]

/-- At scale at least one seventh the entry triple has zero lower prefix. -/
theorem seven_ramp_double (D : SevenRampData U S P a s) (h : RampDouble s a) : False := by
  obtain ⟨ha, hb⟩ := h
  unfold rampMass at hb
  have hu := D.hu
  have hcap := Row14.donorEntry D.hP (D.hS.mono fun _ hn => hn.1)
    (by linarith) (by linarith)
  rw [Shared.profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale _ (by linarith :
    (1 - 4 * a) / 3 ≤ a)] at hcap
  rcases le_total s ((1 + 2 * a) / 3) with hs | hs
  · linarith [D.hm, Shared.profile_monotone D.hP.toIsProfile hs]
  · linarith [D.hm, Shared.profile_sub_le D.hP.toIsProfile hs]

theorem seven_ramp_early (D : SevenRampData U S P a s) (h : RampEarly s a) : False := by
  have h6 := D.hS.mono fun _ hn => And.intro (dvd_trans (by decide : 6 ∣ 30) hn.1) hn.2
  have hcap := A7.profile_le D.hP h6 D.hl.le h.2 h.1
  linarith [D.hl, D.hm]

theorem seven_ramp_late (D : SevenRampData U S P a s) (h : RampLate s a) : False := by
  obtain ⟨ha, hl, hu⟩ := h
  have h6 := D.hS.mono fun _ hn => And.intro (dvd_trans (by decide : 6 ∣ 30) hn.1) hn.2
  have hcap := A7.profile_le D.hP h6 (by norm_num : (2 : ℝ) / 5 ≤ 5 / 12) le_rfl (by linarith)
  linarith [D.hm, Shared.profile_sub_le D.hP.toIsProfile hl]

end Erdos361.Reciprocal
