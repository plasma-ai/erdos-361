module

public import Erdos361.Exact.HalfMiddleTriple
import Erdos361.UpperBound.Rows.T3.Hull
import Erdos361.UpperBound.Rows.T3.MixedTriple
import Erdos361.UpperBound.Rows.T3.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Excluding small positive minima above eleven twenty-fourths

Up to one eighth the reversed pairs suffice except on the central
range, where a mixed triple and two pairs exclude equality at the
transition. Larger scales up to one sixth use a shorter mixed triple.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

private theorem half_middle_central {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (h30 : ∀ᶠ n in U, 30 ∣ n) (hl : 1 / 10 ≤ a) (hu : a ≤ 1 / 9)
    (hp : WindowPairCap P a) : P (11 / 24) < 1 / 8 := by
  generalize hs : (11 : ℝ) / 24 = s
  let p := (1 + a) / 2 - s
  have ha : 0 < a := by linarith
  have hz (z : ℝ) (hz : z ≤ a) : P z = 0 :=
    Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale z hz
  have hmix := T3.mixedTriple_le_of_index (d := 30) (m := 7) (by norm_num) (by norm_num)
    (fun e he hed he4 => T3.seven_le_of_not_dvd_30 he hed he4) hP h30 ha (t := s) (k := 3)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  push_cast at hmix
  rw [max_eq_left (by linarith : 5 * s - 1 - 3 * (3 * a) - 4 * a ≤ 0),
    zero_div, add_zero] at hmix
  have h₁ := hp (p + a) (s - a) (by unfold p; linarith) (by linarith) (by unfold p; linarith)
  have h₂ := hp (s - 2 * a) (p + 2 * a) (by linarith) (by unfold p; linarith)
    (by unfold p; linarith)
  have hE := T3.hull_le hP (leastPositive_actualPeriod hP ha).mem hP.scale 3 0 (by norm_num)
    (show p + 2 * a ≤ s - a by unfold p; linarith) (by norm_num)
  rw [Nat.cast_zero, zero_mul, sub_zero, Nat.cast_ofNat] at hE
  unfold windowMass at hmix h₁ h₂
  rw [hz _ (show s - 3 * a - a ≤ a by linarith)] at hmix
  rw [add_sub_cancel_right, hz p (by unfold p; linarith),
    show s - a - a = s - 2 * a by ring] at h₁
  rw [show p + 2 * a - a = p + a by ring, show s - 2 * a - a = s - 3 * a by ring] at h₂
  change P s < 1 / 8
  have hp' : p = (1 + a) / 2 - s := rfl
  rcases max_choice (1 / 3 - (p + 2 * a)) (s - a - 1 / 3) with h | h <;>
    rw [h] at hE <;> linarith

private theorem half_middle_windows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} {K : ℕ} (hP : StandingProfile U S P a)
    (ha : 0 < a) (hch : c ≤ 1 / 2) (hm : c - 1 / 3 ≤ P c) (hp : WindowPairCap P a)
    (hlo : 1 / 3 < (K - (1 : ℝ)) * a) (hhi : K * a / 4 + 1 / 3 < c)
    (hbot : K * a / 4 + 1 / 3 < (K + (1 : ℝ)) * a) : False := by
  let t := min c (min (((K : ℝ) + 1) * a) ((1 + (2 * K - 1) * a) / 4))
  have ht : K * a / 4 + 1 / 3 < t := lt_min hhi (lt_min hbot (by linarith))
  have htc : t ≤ c := min_le_left _ _
  have htb : t ≤ ((K : ℝ) + 1) * a := (min_le_right _ _).trans (min_le_left _ _)
  have htk : t ≤ (1 + (2 * K - 1) * a) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hrev := windowBound hP ha.le hp t K (by linarith) htb (by linarith)
  linarith [Shared.profile_sub_le hP.toIsProfile htc]

theorem half_middle_reverse {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a c : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (hc : 11 / 24 < c) (hch : c ≤ 1 / 2) (hm : c - 1 / 3 ≤ P c) (ha : 0 ≤ a) :
    2 - 4 * c < a := by
  obtain ⟨ha', hp⟩ := half_middle_pair hP hS hc hch hm ha
  by_contra! hsmall
  rcases le_or_gt a (1 / 12) with h₁ | h₁
  · let K := ⌊(1 / 2) / a⌋₊
    have hK : K * a ≤ 1 / 2 := (le_div_iff₀ ha').mp (Nat.floor_le (by positivity))
    have hK' : 1 / 2 < ((K : ℝ) + 1) * a := (div_lt_iff₀ ha').mp (Nat.lt_floor_add_one _)
    exact half_middle_windows (K := K) hP ha' hch hm hp (by linarith) (by linarith) (by linarith)
  rcases lt_or_ge a (1 / 10) with h | h
  · exact half_middle_windows (K := 5) hP ha' hch hm hp
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt a (1 / 9) with h' | h'
  · have hcentral := half_middle_central hP (hS.mono fun _ hn => hn.1) h h' hp
    linarith [Shared.profile_sub_le hP.toIsProfile (show 11 / 24 ≤ c by linarith)]
  rcases le_or_gt a (1 / 8) with h₈ | h₈
  · exact half_middle_windows (K := 4) hP ha' hch hm hp
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  exact (half_middle_intermediate hP (hS.mono fun _ hn => hn.1) hc hch h₈ (by linarith) hp).not_ge hm

end Erdos361.Reciprocal
