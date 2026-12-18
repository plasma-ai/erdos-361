module

public import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Erdos361.UpperBound.Rows.Row16.G15ShiftedFinite
import Erdos361.UpperBound.Rows.Row16.G15ShiftedLarge
import Erdos361.UpperBound.Rows.Row16.G15ShiftedSmall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The shifted half-pair bound on the upper Row 16 rectangle -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Row16

/-- A saturated quotient with the shifted tails still forces the Row 16 ramp. -/
theorem g15_shifted_saturated_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (h60 : ∀ᶠ n : ℕ in U, 60 ∣ n)
    (hs₀ : 256 / 825 ≤ s) (hs₁ : s ≤ 19 / 60) (ha₀ : 3 / 100 ≤ a) (ha₁ : a ≤ 17 / 200)
    (he : 7 ≤ e) (ho : Odd e) (hno : ¬ e ∣ 60) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hC₀ : 0 ∈ C) (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (htail : ∀ c ∈ C, LabelTail U S e c (1 - 2 * s + 4 * a / 5)) :
    P s ≤ (2 * s - 1 / 6) / 7 := by
  by_cases hs : e = 7 ∨ e = 9 ∨ e = 13
  · exact g15_shifted_small_profile hP h60 hs hs₀ hs₁ ha₀ ha₁ hb hC₀ hcard htail
  by_cases hlarge : 43 ≤ e
  · exact g15_shifted_large_profile hP h60 hlarge ho hs₀ hs₁ ha₀ ha₁ hb hC₀ hcard hmiss htail
  have he' : 11 ≤ e := by obtain ⟨k, hk⟩ := ho; omega
  exact g15_shifted_finite_profile hP h60 he' (lt_of_not_ge hlarge) ho hno (by omega)
    hs₀ hs₁ ha₀ ha₁ hb hC₀ hcard hmiss htail

/-- Under row excess, an arbitrary positive actual period admits a half-pair
bound with the extra physical height (4a/5) on the upper rectangle. -/
theorem halfPairCap_slack {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a Y s u v : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a)
    (h60 : ∀ᶠ n in U, 60 ∣ n) (hs₀ : 256 / 825 ≤ s) (hs₁ : s ≤ 19 / 60)
    (ha₀ : 3 / 100 ≤ a) (ha₁ : a ≤ 17 / 200)
    (hy : IsActualPeriod U S y Y) (hu : 0 ≤ u) (huv : u ≤ v)
    (hbudget : 2 * (u + v) ≤ 1 + Y) (hheight : u + v - 3 * Y / 2 ≤ 1 - 2 * s + 4 * a / 5)
    (hex : (2 * s - 1 / 6) / 7 < P s) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
  by_contra! h
  have hEven : ∀ᶠ n : ℕ in U, Even n := h60.mono fun _ hn =>
    even_iff_two_dvd.mpr ((by decide : 2 ∣ 60).trans hn)
  let δ := windowMass P Y u + windowMass P Y v - Y / 2
  have hδ : 0 < δ := sub_pos.mpr h
  have hM : windowMass P Y u + windowMass P Y v = Y / 2 + δ := by dsimp [δ]; ring
  obtain ⟨e, b, A, B, _, _, θ, _, he, hOdd, _, _, hA₀, hAB, hmiss, _, hcard, _, _, hθ, htail⟩ :=
    saturatedWindowPair_profile hP hEven hy hu huv hbudget hM hδ
  have hno : ¬ e ∣ 60 := by
    intro hd
    obtain ⟨_, hn60, -, hs, -⟩ := (h60.and htail).exists
    exact hs.targetNotDvd (hd.trans hn60)
  have hzero : (0 : ZMod e) ∈ A + B := by
    simpa only [add_zero] using Finset.add_mem_add hA₀ (hAB hA₀)
  have htails (c : ZMod e) (hc : c ∈ A + B) : LabelTail U S e c (1 - 2 * s + 4 * a / 5) := by
    apply labelTail_of_error hP.le_atTop hθ
    filter_upwards [htail] with n hn
    intro z hz hZ
    exact hn.2.2 z (hz.symm ▸ hc) (by
      linarith only [mul_le_mul_of_nonneg_right hheight (Nat.cast_nonneg n), hZ])
  exact hex.not_ge (g15_shifted_saturated_cap hP h60 hs₀ hs₁ ha₀ ha₁
    (A10.seven_le_of_not_dvd_sixty he hno) hOdd hno (htail.mono fun _ hn => hn.1)
    hzero hcard hmiss htails)

end Erdos361.Row16
