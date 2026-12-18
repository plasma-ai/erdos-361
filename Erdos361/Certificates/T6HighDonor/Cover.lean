module

public import Erdos361.Certificates.T6HighDonor.Sound
import Erdos361.Certificates.T6HighDonor.Three
import Erdos361.Certificates.T6HighDonor.Unit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The anchor bound at the two high donor seams -/

@[expose] public section

namespace Erdos361.Certificates.T6HighDonor

/-- At the unit-step seam `h = 16`, the physical facts bound the anchor mass below `B`
throughout `[1223/23100, S/5]`. -/
theorem unit_bound {d g : ℕ} (hd : d = 1) (hg : g < d) {a Δ w : ℝ} {P : ℝ → ℝ}
    {Forb : ℕ → ℝ → ℝ → Prop} (hp : Physical d g a Δ w P Forb) (hs : Seam d 16 a Δ w)
    (hl : 1223 / 23100 ≤ a) (hu : a ≤ 921 / 15400) : P (921 / 3080) < 3 / 56 := by
  subst hd
  exact check_sound (by norm_num) hg hp hs unitTree _ _ _ _ unitTree_checked
    (by norm_num; exact hl) (by norm_num; exact hu) (by norm_num; exact hs.nonneg)
    (by norm_num; linarith only [hs.top, hs.floor, hl, hu])

/-- At the step-three seam `h = 15`, the physical facts bound the anchor mass below `B`
throughout `[1223/23100, S/5]`, for every residue of the least element. -/
theorem three_bound {d g : ℕ} (hd : d = 3) (hg : g < d) {a Δ w : ℝ} {P : ℝ → ℝ}
    {Forb : ℕ → ℝ → ℝ → Prop} (hp : Physical d g a Δ w P Forb) (hs : Seam d 15 a Δ w)
    (hl : 1223 / 23100 ≤ a) (hu : a ≤ 921 / 15400) : P (921 / 3080) < 3 / 56 := by
  subst hd
  exact check_sound (by norm_num) hg hp hs threeTree _ _ _ _ threeTree_checked
    (by norm_num; exact hl) (by norm_num; exact hu) (by norm_num; exact hs.nonneg)
    (by norm_num; linarith only [hs.top, hs.floor, hl, hu])

end Erdos361.Certificates.T6HighDonor
