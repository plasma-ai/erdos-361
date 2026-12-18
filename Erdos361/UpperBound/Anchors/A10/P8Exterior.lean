module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.A9.Anchor
import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.Anchors.A10.P8ExteriorGates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The P8 anchor at minimum scales at least one eighth -/

@[expose] public section

open Filter

namespace Erdos361.A10

/-- At minimum scale at least `1/8`, a positive excess yields a translated Lev
interval containing the omitted target. -/
theorem p8_exterior_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (h60 : ∀ᶠ n : ℕ in U, 60 ∣ n) (ha : 1 / 8 ≤ a) : P (2 / 7) ≤ 3 / 56 := by
  by_contra! hm
  obtain ⟨D⟩ := exists_prefixDonor hP (t := 2 / 7) (by norm_num) (by linarith)
  obtain ⟨hd₂, h, hk, hdh, hL, hR⟩ :=
    p8Exterior_straddles ha D.b_le hm D.d_pos D.k_pos D.span
  have hdn : ∀ᶠ n : ℕ in U, D.d ∣ n :=
    h60.mono fun _ hn => (A9.dvd_sixty D.d_pos (hd₂.trans (by norm_num))).trans hn
  exact D.no_straddle_of_dvd hP hk hdh hdn ⟨hL, hR⟩

/-- The largest-minimum part of the P8 anchor as a reusable prefix bound. -/
theorem p8_exterior_scaled : ScaledPrefixBound 60 (2 / 7) (3 / 56) (1 / 8) (2 / 7) := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ ha _ hm
  exact hm.not_ge (p8_exterior_profile hP (hS.mono fun _ hn => hn.1) ha)

end Erdos361.A10
