module

public import Erdos361.Exact.SevenJoinSmallSupport
import Erdos361.UpperBound.Anchors.A9.Anchor
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.Row15.Main
import Erdos361.UpperBound.Rows.Row15.Rate
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Intermediate minimum scales on the plateau above one quarter -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- At the right endpoint, the preceding affine bound forces a dense
projected window. Four copies fit above minimum scale one thirtieth.
The resulting full zero class contradicts the positive minimum. -/
theorem early_plateau_mid {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (_hl : 1 / 4 < s) (hu : s ≤ 31 / 120) (hm : P s = 1 / 20)
    (ha : 1 / 30 < a) (hb : a ≤ 11 / 120) : False := by
  let b : ℝ := 31 / 120
  have hb₀ : 0 < b := by norm_num [b]
  have hba : a ≤ b - a := by unfold b; linarith
  have ha₀ : 0 < a := by linarith
  have hmass : (2 * b - 1 / 6) / 7 ≤ P b := by
    unfold b
    linarith [Shared.profile_monotone hP.toIsProfile hu]
  have hcap : P (b - a) ≤ (2 * (b - a) - 1 / 6) / 7 := by
    rcases le_total (b - a) (1 / 5) with h | h
    · exact (anchorA9 (by unfold b; linarith) (by linarith)).profile_le hP hd ha₀.le hba
    · exact (Row15.scaled_all h (by unfold b; linarith)).profile_le hP hd ha₀.le hba
  have hgap : (3 / 11) * a < windowMass P a b := by
    unfold windowMass
    linarith
  let T (n : ℕ) := ⌊b * n⌋₊
  let x (n : ℕ) := leastPositive (S n)
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 b) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le hb₀.le))
  have hperiod := Row2.minimumPeriod hP (hd.mono fun _ hn => hn.2) ha₀
  have hlim := Shared.projectedPrefixLimit U S P _ a hP.toIsProfile hperiod T _ hT
  have hrate : Row15.rho 4 = 3 / 11 := by
    have h : (Certificates.Row15Rates.rho 4).val = 3 / 11 := by decide +kernel
    rw [Row15.rho, h]
    norm_num
  have hproj : ∀ᶠ n : ℕ in U, ∃ C : Finset (ZMod 7), C.card = 2 ∧
      T2.PowerQuotient (S n) n (x n) (T n) 4 7 C := by
    filter_upwards [hd, hP.omits, hP.le_atTop (eventually_gt_atTop 0),
      hP.scale.eventually (lt_mem_nhds ha), (hP.scale.const_mul (3 / 11)).eventually_lt hlim hgap]
      with n hn hno hn₀ hscale hdense
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hn'] at hdense
    have hbudget : 4 * T n + 1 ≤ n + x n := by
      have ht : (T n : ℝ) ≤ b * n :=
        Nat.floor_le (mul_nonneg hb₀.le (Nat.cast_nonneg n))
      rw [lt_div_iff₀ hn'] at hscale
      apply Nat.succ_le_of_lt
      exact_mod_cast (show 4 * (T n : ℝ) < n + (x n : ℝ) by
        unfold x
        unfold b at ht
        linarith only [ht, hscale])
    rcases Row15.projectedPower_rate_or_exception hn.1 (Row2.leastPositive_mem hn.2) hn.2 hno
        (by decide) (by decide) hbudget with h | ⟨C, _, hQ, hcard, _⟩
    · rw [hrate] at h
      exact (hdense.not_ge h).elim
    · exact ⟨C, hcard, hQ⟩
  obtain ⟨C, hC⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hproj
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hb₀.le 7
  have hz := seven_join_small_support hP (by norm_num [b]) hmass hC.exists.choose_spec.1
    (hC.mono fun _ hn => hn.2) μ lam hL
  have hw := labelMass_le_width (by decide) hP hb₀.le hL 0
  rcases le_max_iff.mp hw with h | h <;> linarith

end Erdos361.Reciprocal
