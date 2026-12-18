module

public import Erdos361.UpperBound.Rows.Row6.O2DonorFloor
import Erdos361.UpperBound.Rows.Row6.O2TripleFloor
import Erdos361.UpperBound.Rows.Row6.PairCap
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The empty donor and the upper O2 tail

Below `3/28` the consecutive triple forces positive donor mass under excess. At larger scales,
the two repeated-slot triples and a trimmed pair bound the mass above the donor.
-/

@[expose] public section

open Filter

namespace Erdos361.Row6

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The three windows above the donor are bounded on the top part of O2. -/
private theorem o2_terminal_windows (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 3 / 28 ≤ a) (ha₂ : a ≤ 16 / 147)
    (hexcess : 3 / 28 < P (37 / 84)) :
    P (37 / 84) - P (37 / 84 - 3 * a) ≤ 82 / 315 - 173 * a / 120 := by
  generalize hs : (37 / 84 : ℝ) = s at hexcess ⊢
  have ha : 0 < a := by linarith
  have h420 := hclass.mono fun n hn => (by norm_num : 420 ∣ 4620).trans hn
  have hx := leastPositive_actualPeriod hP ha
  have hcap := leastWindowPairCap hP hclass (by rwa [hs]) (by linarith)
  obtain ⟨-, hLip, -⟩ := windowMassBounds (U : Filter ℕ) S P _ a hP.toIsProfile hx
  let u := (1 + a) / 2 - (s - 2 * a)
  have hu : u ≤ s - a := by dsimp [u]; linarith
  have hpair := hcap u (s - 2 * a) (by dsimp [u]; linarith) (by linarith)
    (by dsimp [u]; linarith)
  have hpair' : windowMass P a (s - a) + windowMass P a (s - 2 * a) ≤
      a / 2 + (2 * s - 1 / 2 - 7 * a / 2) := by
    have htrim := hLip u (s - a) hu
    dsimp only [u] at hpair htrim
    linarith only [hpair, htrim]
  have h₁ := repeatedSlotTriple U S P a _ a (s - 2 * a) s 1 hP h420 hx
    (Or.inl rfl) (by linarith) (by linarith) (by linarith)
    (by norm_num; linarith) (by norm_num)
  have h₂ := repeatedSlotTriple U S P a _ a (s - a) s 2 hP h420 hx
    (Or.inr rfl) (by linarith) (by linarith) (by linarith)
    (by norm_num; linarith) (by intro _; linarith)
  norm_num at h₁ h₂
  rw [min_eq_left (by linarith : a ≤ s - 2 * a - a)] at h₁
  rw [min_eq_left (by linarith : a ≤ s - a - a)] at h₂
  have h₁' : 2 * windowMass P a s + windowMass P a (s - 2 * a) ≤
      a + (4 * s - 1 - 6 * a) / 16 := by
    rw [max_eq_right (by linarith)] at h₁
    linarith
  have h₂' : windowMass P a s + 2 * windowMass P a (s - a) ≤
      a + (8 * s - 2 - 11 * a) / 24 := by
    rw [max_eq_right (by linarith)] at h₂
    linarith
  have hsum : windowMass P a s + windowMass P a (s - a) + windowMass P a (s - 2 * a) =
      P s - P (s - 3 * a) := by
    simp only [windowMass, show s - a - a = s - 2 * a by ring,
      show s - 2 * a - a = s - 3 * a by ring]
    ring
  linarith only [hpair', h₁', h₂', hsum, hs]

/-- The empty donor is incompatible with excess throughout O2 from `2/21` onward. -/
theorem profile_le_o2_of_empty_donor (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 2 / 21 ≤ a) (ha₂ : a ≤ 16 / 147)
    (hp : P (37 / 84 - 3 * a) = 0) : P (37 / 84) ≤ 3 / 28 := by
  rcases le_or_gt (3 / 28) a with ha | ha
  · exact le_of_not_gt fun hexcess => by
      have h := o2_terminal_windows hP hclass ha ha₂ hexcess
      linarith
  exact le_of_not_gt fun hexcess => by
    have h := o2_profile_le_donor_add_scale_of_excess hP hclass ha₁ ha₂ hexcess
    linarith

/-- A small donor is excluded on the upper tail by the three terminal windows. -/
theorem profile_le_o2_of_small_donor_tail (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 2099 / 19572 ≤ a) (ha₂ : a ≤ 16 / 147)
    (hp : P (37 / 84 - 3 * a) ≤ (37 / 84 - 4 * a) / 8) : P (37 / 84) ≤ 3 / 28 := by
  exact le_of_not_gt fun hexcess => by
    have h := o2_terminal_windows hP hclass (by linarith) ha₂ hexcess
    linarith

end Erdos361.Row6
