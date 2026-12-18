module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Exact.FourLargePeriod
import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row13.Row
import Erdos361.UpperBound.Rows.Row17.Main
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Large minimum scales at the quarter bound

The quarter bound pins the top of the prefix at the cutoff.
Translated Lev intervals leave two possible minimum scales. In
both cases a triple projection contradicts the quarter mass.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Above one third and below two fifths, a profile attaining the
quarter bound cannot have a minimum at least a third of the cutoff. -/
theorem four_large {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (hs0 : 1 / 3 < s) (hs1 : s < 2 / 5) (has : s / 3 ≤ a) (hmass : s / 4 ≤ P s) :
    False := by
  obtain ⟨D, hw⟩ := A10.exists_prefixDonor_with_span hP (t := s) (by linarith) (by linarith)
  have hb : D.b = s := by
    let t := max D.b (1 / 3)
    have hbt : D.b ≤ t := le_max_left _ _
    have ht : 1 / 3 ≤ t := le_max_right _ _
    have ht' : t ≤ s := max_le D.b_le hs0.le
    have hcap := row13_profile_le hP hS ht (ht'.trans hs1.le)
    have hmono := Shared.profile_monotone hP.toIsProfile hbt
    have hle : s ≤ t := by linarith [D.mass_eq]
    exact le_antisymm D.b_le ((le_max_iff.mp hle).resolve_right hs0.not_ge)
  have h4 : ∀ᶠ n in U, ¬ 4 ∣ n := by
    apply Ultrafilter.eventually_not.mpr
    intro h
    have h60 : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n) := by
      filter_upwards [hS, h] with n hn h4
      exact ⟨by omega, hn.2⟩
    let t := max s (13 / 36)
    have hst : s ≤ t := le_max_left _ _
    have ht : 13 / 36 ≤ t := le_max_right _ _
    have ht' : t ≤ 2 / 5 := max_le hs1.le (by norm_num)
    have hcap := (Row17.scaled_all ht ht').profile_le hP h60 (by linarith)
      (D.b_ge.trans (D.b_le.trans hst))
    have hmono := Shared.profile_monotone hP.toIsProfile hst
    rcases max_cases s (13 / 36) with ⟨he, -⟩ | ⟨he, -⟩ <;> unfold t at hcap hmono <;> linarith
  have heq : P s = s / 4 := le_antisymm (row13_profile_le hP hS hs0.le hs1.le) hmass
  have hspan := D.span
  have hdk : D.d * D.k ≤ 2 := by
    by_contra! h
    have hprod : (3 : ℝ) ≤ D.d * (D.k : ℝ) := by
      exact_mod_cast (show 3 ≤ D.d * D.k by omega)
    linarith [mul_le_mul_of_nonneg_right hprod (show 0 ≤ P s by linarith)]
  have hcases : (D.d = 1 ∧ D.k = 1) ∨ (D.d = 2 ∧ D.k = 1) ∨ (D.d = 1 ∧ D.k = 2) := by
    have hd₂ := (Nat.le_mul_of_pos_right D.d D.k_pos).trans hdk
    have hk₂ := (Nat.le_mul_of_pos_left D.k D.d_pos).trans hdk
    have := D.d_pos
    have := D.k_pos
    by_cases h : D.d = 2
    · rw [h] at hdk
      omega
    · omega
  have hdiv (h : D.d ∣ 30) : ∀ᶠ n in U, D.d ∣ n := hS.mono fun _ hn => h.trans hn.1
  have htarget := (hS.mono fun _ hn => hn.1).and h4
  have hx := leastPositive_actualPeriod hP (by linarith)
  rcases hcases with ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩
  · have h3 := D.no_straddle_of_dvd hP (h := 3) (by simp [hk]) (by simp [hd]) (hdiv (by simp [hd]))
    have h4 := D.no_straddle_of_dvd hP (h := 4) (by simp [hk]) (by simp [hd]) (hdiv (by simp [hd]))
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk, hb, heq] at hw hspan h3 h4
    have ha : 2 * a + 3 * s / 2 = 1 := by
      apply le_antisymm
      · by_contra! h
        linarith [h3 (by linarith)]
      · by_contra! h
        linarith [h4 (by linarith)]
    exact four_large_period hP htarget has hmass hx (by linarith) (by linarith) (by linarith)
  · apply D.no_straddle_of_dvd hP (h := 4) (by simp [hk]) (by simp [hd]) (hdiv (by simp [hd]))
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk, hb, heq] at hspan ⊢
    constructor <;> linarith
  · have h4 := D.no_straddle_of_dvd hP (h := 4) (by simp [hk]) (by simp [hd]) (hdiv (by simp [hd]))
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk, hb, heq] at h4
    have ha : 4 * a + 3 * s / 2 ≤ 1 := by
      by_contra! h
      linarith [h4 (by linarith)]
    have hy : IsActualPeriod U S (fun n => 2 * leastPositive (S n)) (2 * a) := by
      refine ⟨hx.mem.mono fun n hn => ?_, ?_, by linarith⟩
      · rw [two_mul]
        exact (S n).add_mem hn hn
      · simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hx.tendsto.const_mul 2
    exact four_large_period hP htarget has hmass hy (by linarith) (by linarith) (by linarith)

end Erdos361.Reciprocal
