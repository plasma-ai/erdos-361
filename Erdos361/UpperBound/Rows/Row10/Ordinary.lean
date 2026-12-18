module

public import Erdos361.UpperBound.Rows.Row10.OrdinaryWindows
public import Erdos361.Certificates.T1Windows.ConductorJoin
import Erdos361.UpperBound.Rows.Row10.UpperConductors
import Erdos361.UpperBound.Rows.Row10.OrderFiveConductor
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # The ordinary positive-minimum bound on multiples of six -/

@[expose] public section

open Filter

namespace Erdos361.Row10

open Certificates

/-- A profile with strict excess excludes every conductor ceiling on its cutoff strip. -/
theorem strip_conductors_excluded {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} {b : T1Windows.Strip}
    (hP : StandingProfile U S P a) (h6 : ∀ᶠ n : ℕ in U, 6 ∣ n)
    (hl : 9/22 ≤ c) (hr : c ≤ 17/36) (hex : (2*c-1/4)/5 < P c)
    (hb : b ∈ T1Windows.strips) (hlo : (b.left.val : ℝ) ≤ c) (hhi : c ≤ b.right.val) :
    ∀ ce ∈ b.ceilings.zipIdx, ¬ HasConductor U S (5+2*ce.2) (ce.1.val : ℝ) := by
  intro ce hce hC
  rcases T1Windows.strip_conductor_rows hb hce with ⟨h0,hC'⟩ | ⟨he,g,hg,hl',hr',hC'⟩
  · rw [h0,hC'] at hC
    have H : HasConductor U S 5 c := fun θ hθ => hC θ (hlo.trans_lt hθ)
    exact hex.not_ge (profile_le_of_orderFive_conductor hP hl hr H)
  · rw [← hC'] at hC
    have h := profile_le_of_upper_conductor he hg hP h6 hC
    obtain ⟨_, _, _, _, _, hbound⟩ := T1Conductor.gate_geometry he hg
    rw [hl'] at hbound
    rw [hr'] at h
    have hmono := Shared.profile_monotone hP.toIsProfile hhi
    linarith

/-- The order-five upper bound for minimum scales from one hundredth to two twenty-fifths. -/
theorem _root_.Erdos361.row10_ordinary_scaled {c : ℝ} (hl : 9/22 ≤ c) (hr : c ≤ 17/36) :
    ScaledPrefixBound 6 c (2/5*c-1/20) (1/100) (2/25) :=
  ordinary_scaled_of_noConductor hl hr fun _ _ _ _ hP hS he _ hb hlo hhi =>
    strip_conductors_excluded hP (hS.mono fun _ hn => hn.1) hl hr he hb hlo hhi

end Erdos361.Row10
