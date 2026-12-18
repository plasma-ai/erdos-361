module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.A10.P7RankProfile
import Erdos361.UpperBound.Anchors.A10.P7Residual
import Erdos361.UpperBound.Anchors.A10.PairTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The middle-minimum P7 anchor at three tenths -/

@[expose] public section

open Filter

namespace Erdos361.A10

/-- A P7 profile on multiples of sixty at its middle minimum scales has mass at most
`max (3/55) (a/2)` at the cutoff three tenths. -/
theorem p7_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (ha : 17 / 200 ≤ a) (ha' : a ≤ 3 / 20) : P (3 / 10) ≤ max (3 / 55) (a / 2) := by
  by_contra! hex
  have ha0 : 0 < a := by linarith
  have hresidual := p7_residual_profile hP h60 ha ha'
  let u : ℝ := 3 / 10 - a
  have hw : a / 2 < windowMass P a u + windowMass P a (3 / 10) := by
    unfold windowMass
    have heq : u - a = 3 / 10 - 2 * a := by dsimp [u]; ring
    rw [heq]
    dsimp [u]
    linarith
  obtain ⟨e, b, C, he, hodd, hno, _, hzero, hcard, _, hb, htail⟩ := exists_fourfoldPairTail hP h60 ha0
    (u := u) (v := 3 / 10) (by dsimp [u]; linarith) (by dsimp [u]; linarith)
    (by dsimp [u]; linarith) hw
  have hnew : ∀ c ∈ C, LabelTail U S e c (31 / 80) := by
    intro c hc ε hε
    filter_upwards [htail c hc ε hε] with n hn
    intro z hz hbound
    apply hn z hz
    exact (mul_le_mul_of_nonneg_right (by dsimp [u]; linarith) (Nat.cast_nonneg n)).trans hbound
  have hcap := p7_ranked_profile hP h60 ha he hodd hno hb hzero hcard hnew
  linarith [le_max_left (3 / 55 : ℝ) (a / 2)]

/-- The scale-dependent A10 P7 anchor, packaged as ordinary scaled prefix bounds. -/
theorem p7_scaled {u : ℝ} (_hu₀ : 17 / 200 ≤ u) (hu₁ : u ≤ 3 / 20) :
    ScaledPrefixBound 60 (3 / 10) (max (3 / 55) (u / 2)) (17 / 200) u := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ ha hau hex
  have hprofile := p7_profile hP (hS.mono fun _ hn => hn.1) ha (hau.trans hu₁)
  have hcap : max (3 / 55 : ℝ) (a / 2) ≤ max (3 / 55) (u / 2) :=
    max_le_max le_rfl (by linarith)
  exact (hprofile.trans hcap).not_gt hex

end Erdos361.A10
