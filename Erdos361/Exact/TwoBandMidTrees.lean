module

public import Erdos361.UpperBound.Rows.Row20.Basic
import Erdos361.Exact.TwoBandMidDonor
import Erdos361.Exact.TwoBandMidTreesSound
import Erdos361.UpperBound.Anchors.A15.HighDonor
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The two remaining reflected donor intervals at equality -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open A15 Shared Row20 Certificates

/-- The doubled window bounds and the growth estimate forbid both
remaining donor brackets, even at the minimum admissible prefix mass. -/
theorem two_band_mid_trees {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hal : 1223 / 23100 ≤ a) (har : a ≤ anchor / 5) (hex : benchmark ≤ P anchor)
    (hv : windowMass P a (anchor - a) ≤ a / 4)
    (hg : windowMass P a (anchor - a) + windowMass P a (2 * (anchor - 3 * a)) ≤ a / 2)
    (hpair : windowMass P a anchor + windowMass P a (anchor - 2 * a) ≤ a / 2)
    (hgrowth : 2 * windowMass P a (anchor - 3 * a) ≤ windowMass P a (2 * (anchor - 3 * a)))
    (hpf : benchmark - 7 * a / 8 ≤ P (anchor - 4 * a)) : False := by
  let p := P (anchor - 4 * a)
  change benchmark - 7 * a / 8 ≤ p at hpf
  obtain ⟨D, h, hk, hcases, hright, hleft⟩ := two_band_mid_donor_third hP hS hal har hpf
  have ha : 0 < a := by linarith
  have hd₀ : 0 < D.step := D.positive.1
  have : NeZero D.step := ⟨hd₀.ne'⟩
  have hx := Row2.minimumPeriod hP (hS.mono fun _ hn => hn.2) ha
  have hres : ∀ᶠ n : ℕ in U, (leastPositive (S n) : ZMod D.step) = (D.residue.val : ℕ) := by
    filter_upwards [D.realized] with n hn
    rw [hn, ZMod.natCast_zmod_val]
  have hstep : D.step ∣ 420 := by
    rcases hcases with ⟨hd, -⟩ | ⟨hd, -⟩ <;> rw [hd] <;> norm_num
  have hdvd : ∀ᶠ n : ℕ in U, D.step ∣ n := hS.mono fun _ hn => hstep.trans hn.1
  have hpack := D.packing
  rw [hk] at hpack
  push_cast at hpack
  have hd₁ : (1 : ℝ) ≤ D.step := by exact_mod_cast hd₀
  have hΔ : 0 ≤ D.span - D.step * p := by linarith only [hpack.1]
  have hwin (t : ℝ) : windowMass P a t = P t - P (t - a) := rfl
  have hphys : T6HighDonor.Physical D.step D.residue.val a (D.span - D.step * p)
      (a + D.step * p) P (fun v c c' => ReceiverHole U S D.step v c c') :=
    { reflect := fun i j v c c' hi hj hmod hlo hhi =>
        receiverHole_reflect D hP hk hdvd ha.le hΔ hi hj hmod hlo hhi
      union := fun _ _ _ _ _ hlt h₁ h₂ => ReceiverHole.union hlt h₁ h₂
      shrink := fun _ _ _ _ _ hc hc' h => ReceiverHole.shrink hc hc' h
      translate := fun _ _ _ _ h => ReceiverHole.translate hP.le_atTop hx hres h
      strip := fun _ _ A hcc hA => receiverHole_strip hP hd₀ hcc A hA
      zero := fun t ht => profileZeroBelowScale U S P a hP.toIsProfile hP.scale t ht
      mono := profile_monotone hP.toIsProfile
      pair := by
        rw [hwin, hwin, show anchor - 2 * a - a = 921 / 3080 - 3 * a by norm_num [anchor]; ring,
          show anchor - 2 * a = 921 / 3080 - 2 * a by norm_num [anchor],
          show anchor - a = 921 / 3080 - a by norm_num [anchor], anchor] at hpair
        exact hpair
      diag := by
        rw [hwin, show anchor - a - a = 921 / 3080 - 2 * a by norm_num [anchor]; ring,
          show anchor - a = 921 / 3080 - a by norm_num [anchor]] at hv
        exact hv
      growth := by
        rw [hwin (anchor - 3 * a), show anchor - 3 * a - a = 921 / 3080 - 4 * a by
          norm_num [anchor]; ring, show anchor - 3 * a = 921 / 3080 - 3 * a by norm_num [anchor]]
          at hgrowth
        rw [hwin (anchor - a), show anchor - a - a = 921 / 3080 - 2 * a by norm_num [anchor]; ring,
          show anchor - a = 921 / 3080 - a by norm_num [anchor],
          show anchor - 3 * a = 921 / 3080 - 3 * a by norm_num [anchor]] at hg
        linarith only [hg, hgrowth] }
  have hp₀ : benchmark - 7 * a / 8 ≤ p := hpf
  norm_num [benchmark] at hp₀
  have hseam : T6HighDonor.ClosedSeam D.step h a (D.span - D.step * p) (a + D.step * p) :=
    { nonneg := hΔ
      top := by
        have := hpack.2.2
        norm_num [anchor] at this ⊢
        linarith only [this]
      floor := by nlinarith only [hp₀, hd₁]
      right := by linarith only [hright]
      left := by linarith only [hleft]
      packing := by linarith only [hpack.2.1] }
  have hex' : (3 / 56 : ℝ) ≤ P (921 / 3080) := by simpa only [benchmark, anchor] using hex
  have har' : a ≤ 921 / 15400 := by norm_num [anchor] at har; exact har
  have hg' : D.residue.val < D.step := ZMod.val_lt _
  rcases hcases with ⟨hd, rfl⟩ | ⟨hd, rfl⟩
  · exact (T6HighDonor.unit_closed_bound hd hg' hphys hseam hal har').not_ge hex'
  · exact (T6HighDonor.three_closed_bound hd hg' hphys hseam hal har').not_ge hex'

end Erdos361.Reciprocal
