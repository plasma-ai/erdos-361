module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.Rows.Row15.Main
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Large minimum scales where the order-seven ramp meets the interval

A strictly increasing upper bound forces the greatest member to
reach the endpoint in the limit. For a prefix of width less than
one sixth, the translated Lev intervals for five through nine
terms leave only the tie at 37/150.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- A large minimum is possible only at the right endpoint. At the tie
the width condition can be weak. -/
theorem seven_ramp_large {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hlo : 1 / 5 < s) (hhi : s ≤ 37 / 150)
    (hm : (2 * s - 1 / 6) / 7 ≤ P s) (ha : s - 1 / 6 < a ∨ 2 / 25 ≤ a) :
    s = 37 / 150 ∧ 1 / 5 ≤ a := by
  have ha₀ : s - 1 / 6 ≤ a := by rcases ha with h | h <;> linarith
  obtain ⟨D, hw⟩ := A10.exists_prefixDonor_with_span hP (t := s) (by linarith) (by linarith)
  have hb : D.b = s := by
    let t := max D.b (1 / 5)
    have hbt : D.b ≤ t := le_max_left _ _
    have ht : 1 / 5 ≤ t := le_max_right _ _
    have ht' : t ≤ 37 / 150 := max_le (D.b_le.trans hhi) (by norm_num)
    have hcap := (Row15.scaled_all ht ht').profile_le hP hd (by linarith) (D.b_ge.trans hbt)
    have hmass := Shared.profile_monotone hP.toIsProfile hbt
    have hle : s ≤ t := by linarith [D.mass_eq]
    exact le_antisymm D.b_le ((le_max_iff.mp hle).resolve_right hlo.not_ge)
  have hcap := (Row15.scaled_all hlo.le hhi).profile_le hP hd
    (by linarith) (D.b_ge.trans D.b_le)
  have hspan := D.span
  have hdk : D.d * D.k ≤ 4 := by
    by_contra! h
    have hprod : (5 : ℝ) ≤ D.d * (D.k : ℝ) := by
      exact_mod_cast (show 5 ≤ D.d * D.k by omega)
    linarith [mul_le_mul_of_nonneg_right hprod (show 0 ≤ P s by linarith)]
  have hcases : D.d = 1 ∧ D.k = 1 ∨ D.d = 1 ∧ D.k = 2 ∨ D.d = 1 ∧ D.k = 3 ∨
      D.d = 1 ∧ D.k = 4 ∨ D.d = 2 ∧ D.k = 1 ∨ D.d = 2 ∧ D.k = 2 ∨
      D.d = 3 ∧ D.k = 1 ∨ D.d = 4 ∧ D.k = 1 := by
    have hd₄ := (Nat.le_mul_of_pos_right D.d D.k_pos).trans hdk
    have hk₄ := (Nat.le_mul_of_pos_left D.k D.d_pos).trans hdk
    have := D.d_pos
    have := D.k_pos
    interval_cases D.d <;> interval_cases D.k <;> omega
  have hdiv (h : D.d ∣ 60) : ∀ᶠ n in U, D.d ∣ n := hd.mono fun _ hn => h.trans hn.1
  have hstop (j : ℕ) (hj : 2 * D.k ≤ j) (hdj : D.d ∣ j) (hd₀ : D.d ∣ 60) :
      D.left j < 1 → D.right j ≤ 1 := fun hl =>
    le_of_not_gt fun hu => D.no_straddle_of_dvd hP hj hdj (hdiv hd₀) ⟨hl, hu⟩
  by_contra hbad
  rcases hcases with ⟨h, hk⟩ | ⟨h, hk⟩ | ⟨h, hk⟩ | ⟨h, hk⟩ | ⟨h, hk⟩ |
    ⟨h, hk⟩ | ⟨h, hk⟩ | ⟨h, hk⟩
  · have h5 := hstop 5 (by simp [hk]) (by simp [h]) (by simp [h])
    have h6 := hstop 6 (by simp [hk]) (by simp [h]) (by simp [h])
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, h, hk, hb] at hw hspan h5 h6
    have hlt : a < 1 / 5 := by
      by_contra! h
      exact hbad ⟨by linarith, h⟩
    specialize h5 (by linarith)
    specialize h6 (by linarith)
    linarith
  · have h5 := hstop 5 (by simp [hk]) (by simp [h]) (by simp [h])
    have h6 := hstop 6 (by simp [hk]) (by simp [h]) (by simp [h])
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, h, hk, hb] at hw hspan h5 h6
    specialize h5 (by linarith)
    specialize h6 (by linarith)
    linarith
  · have h6 := hstop 6 (by simp [hk]) (by simp [h]) (by simp [h])
    have h7 := hstop 7 (by simp [hk]) (by simp [h]) (by simp [h])
    have h8 := hstop 8 (by simp [hk]) (by simp [h]) (by simp [h])
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, h, hk, hb] at hw hspan h6 h7 h8
    specialize h6 (by linarith)
    specialize h7 (by linarith)
    specialize h8 (by linarith)
    linarith
  · have h8 := hstop 8 (by simp [hk]) (by simp [h]) (by simp [h])
    have h9 := hstop 9 (by simp [hk]) (by simp [h]) (by simp [h])
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, h, hk, hb] at hw hspan h8 h9
    have hlt : s - 1 / 6 < a := by rcases ha with h | h <;> linarith
    specialize h8 (by linarith)
    specialize h9 (by linarith)
    linarith
  · have h6 := hstop 6 (by simp [hk]) (by simp [h]) (by simp [h])
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, h, hk, hb] at hw hspan h6
    specialize h6 (by linarith)
    linarith
  · have h8 := hstop 8 (by simp [hk]) (by simp [h]) (by simp [h])
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, h, hk, hb] at hw hspan h8
    specialize h8 (by linarith)
    linarith
  · have h6 := hstop 6 (by simp [hk]) (by simp [h]) (by simp [h])
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, h, hk, hb] at hw hspan h6
    specialize h6 (by linarith)
    linarith
  · have h8 := hstop 8 (by simp [hk]) (by simp [h]) (by simp [h])
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, h, hk, hb] at hw hspan h8
    specialize h8 (by linarith)
    linarith

/-- Any competitive profile with minimum scale at least 2/25 fills
the final interval and has no mass below it. -/
theorem seven_join_large {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hm : 7 / 150 ≤ P (37 / 150)) (ha : 2 / 25 ≤ a) :
    P (37 / 150) = 7 / 150 ∧ P (1 / 5) = 0 := by
  obtain ⟨_, ha₅⟩ := seven_ramp_large (s := 37 / 150) hP hd (by norm_num) le_rfl
    (by linarith) (Or.inr ha)
  have hcap := (Row15.scaled_all (by norm_num) (le_refl (37 / 150 : ℝ))).profile_le hP hd
    (by linarith) (by
      by_contra! h
      have := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ h.le
      linarith)
  exact ⟨by linarith, Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ ha₅⟩

end Erdos361.Reciprocal
