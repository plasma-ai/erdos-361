module

public import Erdos361.UpperBound.Shared.Scaled
public import Erdos361.UpperBound.MiddleGluing
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The order-eleven ramp and its geometric anchor -/

@[expose] public section

open Filter

namespace Erdos361.Row20

/-- The left endpoint of the order-eleven ramp. -/
noncomputable def left : ℝ := 83 / 280

/-- The right endpoint of the order-eleven ramp. -/
noncomputable def right : ℝ := 3 / 10

/-- The geometric join inside the order-eleven ramp. -/
noncomputable def anchor : ℝ := 921 / 3080

/-- The geometric upper bound at the join. -/
noncomputable def benchmark : ℝ := 3 / 56

/-- The affine order-eleven bound. -/
noncomputable def ramp (s : ℝ) : ℝ := (3 * s - 3 / 10) / 11

/-- The first transition away from the small minimum scales. -/
noncomputable def shortStart : ℝ := 414127999 / 32541250000

/-- The transition from the reverse-window proof to the joint duals. -/
noncomputable def middleStart : ℝ := 27 / 1000

/-- The transition from the joint duals to the high proof. -/
noncomputable def highStart : ℝ := 1223 / 29260

/-- The transition from the high proof to the exterior proof. -/
noncomputable def exteriorStart : ℝ := 151 / 2310

/-- The clipped geometric anchor lies below the ramp throughout its domain. -/
theorem clipped_le_ramp {s : ℝ} (hl : left ≤ s) (hr : s ≤ right) :
    benchmark + max 0 (s - anchor) ≤ ramp s := by
  rw [add_max, add_zero, max_le_iff]
  norm_num [left] at hl
  norm_num [right] at hr
  norm_num [benchmark, anchor, ramp]
  constructor <;> linarith

/-- Any profile bounded at the join satisfies the ramp bound at the given cutoff. -/
theorem profile_le_ramp_of_anchor {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} (hP : IsProfile l S P) {s : ℝ} (hl : left ≤ s) (hr : s ≤ right)
    (hanchor : P anchor ≤ benchmark) : P s ≤ ramp s := by
  have hclip := clipped_le_ramp hl hr
  by_cases hsa : s ≤ anchor
  · exact (Shared.profile_monotone hP hsa).trans
      (hanchor.trans ((le_add_of_nonneg_right (le_max_left _ _)).trans hclip))
  · have hs := Shared.profile_sub_le hP (le_of_not_ge hsa)
    rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hsa))] at hclip
    linarith

/-- A strict excess over the ramp forces a strict excess at the join. -/
theorem anchor_excess_of_ramp_excess {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} (hP : IsProfile l S P) {s : ℝ} (hl : left ≤ s) (hr : s ≤ right)
    (hex : ramp s < P s) : benchmark < P anchor :=
  lt_of_not_ge fun h => hex.not_ge (profile_le_ramp_of_anchor hP hl hr h)

/-- A scale-restricted bound at the join supplies the ramp on the same scale range. -/
theorem scaled_ramp_of_anchor {d : ℕ} {aLo aHi s : ℝ} (hl : left ≤ s) (hr : s ≤ right)
    (h : ScaledPrefixBound d anchor benchmark aLo aHi) :
    ScaledPrefixBound d s (ramp s) aLo aHi :=
  Shared.scaledPrefixBound_of_profiles fun _ _ _ _ hP hS _ hlo hhi hex =>
    hex.not_ge (profile_le_ramp_of_anchor hP.toIsProfile hl hr (h.profile_le hP hS hlo hhi))

/-- The fixed stronger bound on multiples of 4620 suffices for their whole ramp. -/
theorem ramp_of_4620_anchor {s : ℝ} (hl : left ≤ s) (hr : s ≤ right)
    (h : MiddleThreshold 4620 anchor benchmark) : ScaledPrefixBound 4620 s (ramp s) 0 s :=
  scaled_ramp_of_anchor hl hr (h.scaledPrefixBound 0 s)

/-- A complete scale cover of the ramp gives the row in the middle certificate. -/
theorem holds_of_scaled
    (h : ∀ s, left ≤ s → s ≤ right → ScaledPrefixBound 420 s (ramp s) 0 s) :
    (⟨420, 83/280, 3/10, 3/11, -3/110⟩ : MiddleRow).Holds := by
  intro s hl hr
  norm_num at hl hr ⊢
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ 1 := by linarith
  have hv : 0 ≤ ramp s := by unfold ramp; linarith
  have hrow := (h s (by simpa [left] using hl) (by simpa [right] using hr)).middleThreshold
    le_rfl le_rfl hs0 hs1 hv
  convert hrow using 1
  unfold ramp
  ring

end Erdos361.Row20
