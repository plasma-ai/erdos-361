module

public import Erdos361.UpperBound.Rows.Row24.PackingPrefix
import all Erdos361.UpperBound.Rows.Row24.ParameterFourGrowth
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Doubling the short prefix on the terminal strip at 11/36

The step times the Lev parameter is at most six. Arity 12,
14 or 15 excludes every type except step one with parameter
at least two. For these types the double has at least three
times the prefix mass.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared Row24

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a v : ℝ}

private theorem terminal_types {d k : ℕ} (hd : 0 < d) (hk : 0 < k) (h : d * k ≤ 6) :
    d = 1 ∧ 2 ≤ k ∨ d = 1 ∧ k = 1 ∨ d = 2 ∧ k = 1 ∨ d = 2 ∧ k = 2 ∨
    d = 2 ∧ k = 3 ∨ d = 3 ∧ k = 1 ∨ d = 3 ∧ k = 2 ∨ d = 4 ∧ k = 1 ∨
    d = 5 ∧ k = 1 ∨ d = 6 ∧ k = 1 := by
  have hd' : d ≤ 6 := (Nat.le_mul_of_pos_right d hk).trans h
  have hk' : k ≤ 6 := (Nat.le_mul_of_pos_left k hd).trans h
  interval_cases d <;> interval_cases k <;> omega

set_option maxHeartbeats 800000 in
private theorem terminal_donor (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 2 / 31 ≤ a) (hb : a ≤ 327 / 5000) (hv : v = 7 / 36 - 3 * a / 2)
    (hp : a / 12 ≤ P v) (X : PackingPrefix U S P a v) : X.d = 1 ∧ 2 ≤ X.k := by
  have hspan := X.span
  have htop := X.span_hi
  have hbound := X.b_le
  have hdk : X.d * X.k ≤ 6 := by
    by_contra! h
    have h₇ : (7 : ℝ) ≤ X.d * (X.k : ℝ) := by exact_mod_cast h
    linarith only [hspan, hbound, hv, ha, hp, mul_le_mul_of_nonneg_right h₇
      (by linarith : 0 ≤ P v)]
  have hno (i : ℕ) (hi : 2 * X.k ≤ i) (hdi : X.d ∣ i) (hd : X.d ∣ 4620) :
      1 ≤ X.left i ∨ X.right i ≤ 1 := by
    by_contra! h
    exact X.no_straddle_of_dvd hP hi hdi (hD.mono fun _ hn => hd.trans hn) h
  rcases terminal_types X.d_pos X.k_pos hdk with h | ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ |
    ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩
  · exact h
  all_goals
    simp only [hd, hk, A10.PrefixDonor.left, A10.PrefixDonor.right] at hno htop hspan
    norm_num at htop hspan
  · have h₁ := hno 14 (by decide) (by decide) (by decide)
    have h₂ := hno 15 (by decide) (by decide) (by decide)
    norm_num at h₁ h₂
    rcases h₁ with h | h <;> rcases h₂ with h' | h' <;> linarith only [h, h', hspan, htop, hbound, ha, hb, hp, hv]
  · have h := hno 14 (by decide) (by decide) (by decide)
    norm_num at h
    rcases h with h | h <;> linarith only [h, hspan, htop, hbound, ha, hb, hp, hv]
  · have h := hno 12 (by decide) (by decide) (by decide)
    norm_num at h
    rcases h with h | h <;> linarith only [h, hspan, htop, hbound, ha, hb, hp, hv]
  · have h := hno 12 (by decide) (by decide) (by decide)
    norm_num at h
    rcases h with h | h <;> linarith only [h, hspan, htop, hbound, ha, hb, hp, hv]
  · have h₁ := hno 12 (by decide) (by decide) (by decide)
    have h₂ := hno 15 (by decide) (by decide) (by decide)
    norm_num at h₁ h₂
    rcases h₁ with h | h <;> rcases h₂ with h' | h' <;> linarith only [h, h', hspan, htop, hbound, ha, hb, hp, hv]
  · have h := hno 12 (by decide) (by decide) (by decide)
    norm_num at h
    rcases h with h | h <;> linarith only [h, hspan, htop, hbound, ha, hb, hp, hv]
  · have h := hno 12 (by decide) (by decide) (by decide)
    norm_num at h
    rcases h with h | h <;> linarith only [h, hspan, htop, hbound, ha, hb, hp, hv]
  · have h := hno 15 (by decide) (by decide) (by decide)
    norm_num at h
    rcases h with h | h <;> linarith only [h, hspan, htop, hbound, ha, hb, hp, hv]
  · have h := hno 12 (by decide) (by decide) (by decide)
    norm_num at h
    rcases h with h | h <;> linarith only [h, hspan, htop, hbound, ha, hb, hp, hv]

theorem thirteen_join_terminal_double (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 2 / 31 ≤ a) (hb : a ≤ 327 / 5000) (hv : v = 7 / 36 - 3 * a / 2)
    (hp : a / 12 ≤ P v) : 3 * P v ≤ P (2 * v) - P (2 * a) := by
  have hp' : 0 < P v := by linarith
  obtain ⟨X⟩ := exists_packingPrefix hP (by linarith) hp'
  obtain ⟨hd, hk⟩ := terminal_donor hP hD ha hb hv hp X
  have hspan := X.span
  norm_num [hd] at hspan
  have h₂ : (2 : ℝ) ≤ X.k := by exact_mod_cast hk
  have hmin : min (X.b - a) (2 * P v) = 2 * P v :=
    min_eq_right ((mul_le_mul_of_nonneg_right h₂ hp'.le).trans hspan)
  have h := levMass_le_profile hP X hd hp' (by decide : 1 ≤ 2)
  norm_num [levMass, Finset.sum_range_succ, hmin] at h
  linarith only [h, profile_monotone hP.toIsProfile (mul_le_mul_of_nonneg_left X.b_le
    (by norm_num : (0 : ℝ) ≤ 2))]

end Erdos361.Reciprocal
