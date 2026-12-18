module

public import Erdos361.Exact.SevenEndMidOrder
public import Erdos361.Exact.SevenEndMidWindows
import Erdos361.Exact.SevenEndZeroPair
import Mathlib.Tactic.Linarith

/-! # Intermediate minima at eleven twenty-fourths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- At the order-seven endpoint a profile reaching one eighth cannot
have minimum scale in [1/16, 5/42]. -/
theorem seven_endpoint_mid {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (hm : 1 / 8 ≤ P (11 / 24)) (hl : 1 / 16 ≤ a) (hu : a ≤ 5 / 42) : False := by
  have h30 := hS.mono fun _ hn => hn.1
  have hpair (u v : ℝ) (hu₀ : 0 ≤ u) (huv : u ≤ v) (hbud : 2 * (u + v) ≤ 1 + a) :
      windowMass P a u + windowMass P a v ≤ a / 2 := by
    by_contra! hgt
    obtain ⟨e, b, C, he, hc, hcard, hmiss, htgt, htail⟩ :=
      seven_mid_order hP h30 hm hl hu hu₀ huv hbud hgt
    have ha := (seven_end_pair hP h30 (by linarith) hm
      (he.imp_right Or.inl) hc hcard hmiss htgt htail).1
    linarith
  apply seven_mid_windows hP h30 hm hl hu
  intro u v hu₀ hv₀ hbud
  rcases le_total u v with h | h
  · exact hpair u v hu₀ h hbud
  · rw [add_comm]
    exact hpair v u hv₀ h (by linarith)

end Erdos361.Reciprocal
