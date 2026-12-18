module

public import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Erdos361.UpperBound.General.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sharp tails from an excessive doubled pair on multiples of sixty -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.A10

/-- A doubled pair of least-period windows exceeding half a period has a fixed odd
quotient and fills the half-word support at the exact physical height. -/
theorem exists_fourfoldPairTail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a u v : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n) (ha : 0 < a)
    (hu : 0 ≤ u) (huv : u ≤ v) (hbudget : 2 * (u + v) ≤ 1 + a)
    (hex : a / 2 < windowMass P a u + windowMass P a v) :
    ∃ (e : ℕ) (b : ZMod e) (C : Finset (ZMod e)), 7 ≤ e ∧ Odd e ∧ ¬ e ∣ 60 ∧
      b ≠ 0 ∧ 0 ∈ C ∧ 2 * C.card + 1 = e ∧ b ∉ C + C ∧
      (∀ᶠ n : ℕ in U, (n : ZMod e) = b) ∧ ∀ c ∈ C, LabelTail U S e c (u + v - 3 * a / 2) := by
  classical
  have hEven : ∀ᶠ n : ℕ in U, Even n := h60.mono fun _ hn =>
    even_iff_two_dvd.mpr ((by decide : 2 ∣ 60).trans hn)
  let δ := windowMass P a u + windowMass P a v - a / 2
  have hδ : 0 < δ := sub_pos.mpr hex
  have hm : windowMass P a u + windowMass P a v = a / 2 + δ := by dsimp [δ]; ring
  obtain ⟨e, b, A, B, _, _, θ, _, he, heOdd, _, hb, hA₀, hAB, hmiss, _, hcard, _, _, hθ, htail⟩ :=
    saturatedWindowPair_profile hP hEven (leastPositive_actualPeriod hP ha) hu huv hbudget hm hδ
  have hno : ¬ e ∣ 60 := by
    intro hd
    obtain ⟨n, hdn, -, hsat, -⟩ := (h60.and htail).exists
    exact hsat.targetNotDvd (hd.trans hdn)
  have hzero : (0 : ZMod e) ∈ A + B := by
    simpa using Finset.add_mem_add hA₀ (hAB hA₀)
  refine ⟨e, b, A + B, seven_le_of_not_dvd_sixty he hno, heOdd, hno, hb, hzero,
    hcard, hmiss, htail.mono (fun _ hn => hn.1), fun c hc => ?_⟩
  apply labelTail_of_error hP.le_atTop hθ
  filter_upwards [htail] with n hn
  exact fun z hz hcut => hn.2.2 z (hz.symm ▸ hc) hcut.le

end Erdos361.A10
