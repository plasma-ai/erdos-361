module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The order-four interval at a large minimum -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The prefix has span less than twice its mass, so the first Lev
type applies. A top above one quarter would put the target strictly
inside the fourfold interval. -/
theorem first_plateau_large {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hl : 1 / 4 ≤ s) (hu : s < 3 / 10) (ha : 1 / 5 ≤ a) (hm : P s = 1 / 20) :
    P (1 / 4) - P (1 / 5) = 1 / 20 := by
  have hp : 0 < P s := by linarith
  obtain ⟨D⟩ := A10.exists_prefixDonor hP (by linarith) hp
  have htop := D.b_le
  have hspan := D.span
  have hdk : D.d * D.k < 2 := by
    by_contra! h
    have hprod : (2 : ℝ) ≤ D.d * (D.k : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hprod hp.le]
  have hd := D.d_pos
  have hk := D.k_pos
  have hd' : D.d = 1 := by have := Nat.le_mul_of_pos_right D.d hk; omega
  have hk' : D.k = 1 := by have := Nat.le_mul_of_pos_left D.k hd; omega
  norm_num [hd', hk'] at hspan
  have hb : D.b ≤ 1 / 4 := by
    by_contra! h
    apply D.no_straddle_of_dvd hP (h := 4) (by omega) (by simp [hd']) (by simp [hd'])
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk']
    exact ⟨by linarith, by linarith⟩
  rw [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ ha]
  linarith [D.mass_eq, Shared.profile_monotone hP.toIsProfile hb,
    Shared.profile_monotone hP.toIsProfile hl]

end Erdos361.Reciprocal
