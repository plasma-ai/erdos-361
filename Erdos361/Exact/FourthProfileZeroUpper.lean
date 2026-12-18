module

public import Erdos361.Exact.FourthProfileZeroUpperParity
import Erdos361.Exact.FourthProfileZeroFixedLargeSix
import Erdos361.Exact.FourthProfileZeroMixed
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row0Ranges.G38Powers
import Erdos361.UpperBound.Rows.Row0Ranges.UpperExteriorWords
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Exterior minima at least one sixteenth at the fourth join -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row25 Row0Ranges

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a w : ℝ}

/-- Once the third window disappears the physical sixfold, sevenfold and
step-two estimates cover the remaining three scales. -/
theorem fourth_zero_two_windows (D : FourthZeroData U S P a) (ha : 7 / 90 ≤ a) : False := by
  rcases le_or_gt a (1 / 12) with hu | hu
  · have hM := Row0Ranges.g38_top_quarter D.hP D.hd (by linarith) (by linarith)
    have hp : 1 / 30 - a / 4 ≤ windowMass P a (7 / 30 - a) := by
      unfold windowMass at hM ⊢
      rw [Shared.profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
        (7 / 30 - a - a) (by linarith)]
      linarith [D.hm]
    rcases le_or_gt a (19 / 240) with h | h
    · have hT := fourth_zero_physical_six D (by linarith) h
      rw [max_eq_left (by linarith)] at hT
      linarith
    exact fourth_zero_seven_slots D h.le hu hp
  exact fourth_zero_large_two_windows D hu

set_option maxHeartbeats 800000 in
/-- The nine allocated copies exclude parameter four. For parameter five,
the short slot is charged at triple cost once its width drops to a third. -/
private theorem unit_parameter (D : FourthZeroData U S P a) (ha : 1 / 16 ≤ a)
    (hu : a ≤ 7 / 90) {k : ℕ} {ρ : ZMod 1} (Y : HighDonor U S P a (7 / 30 - 2 * a) w 1 k ρ)
    (hp : 0 < P (7 / 30 - 2 * a)) (hk : 4 ≤ k) (hk' : k ≤ 6) : False := by
  have hsum := fourth_zero_three_windows D
  have hw := fourth_zero_bottom_window D ha
  have hpack := Y.packing
  have hspan := Y.span_le
  have hT := fourth_zero_physical_six D (by linarith) (by linarith)
  have hmix := fourth_zero_strict_mixed D (t := 7 / 30 - 2 * a)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [hw] at hmix
  have hdiv := D.hd.mono fun _ hn => (by decide : 4620 ∣ 60060).trans hn
  interval_cases k
  · have hword := exterior_donor_word D.hP D.hd (by linarith) Y (by linarith) hp (by decide)
      (v := 7 / 30) (u := 7 / 30 - 2 * a) (b := 2) (c := 1) (h := 4) (j := 1)
      (by norm_num; linarith) (by norm_num) (by decide) (by norm_num; linarith) (by decide)
    rw [hw] at hword
    have h := Y.omits D.hP hdiv (q := 1) (H := 13) (by decide) (by decide) (by decide)
      (Or.inl (by decide))
    norm_num [high_levLower, high_levUpper] at hpack hword h
    rcases le_max_iff.mp hT with hT | hT <;> rcases h with h | h <;>
      linarith only [ha, hu, hword, hsum, hT, hspan, hpack, h]
  · norm_num at hpack
    rcases le_or_gt a (7 / 100) with hl | hl
    · have h := Y.omits D.hP hdiv (q := 1) (H := 12) (by decide) (by decide) (by decide)
        (Or.inl (by decide))
      norm_num [high_levLower, high_levUpper] at h
      rcases le_max_iff.mp hT with hT | hT <;> rcases h with h | h <;>
        linarith only [ha, hl, hmix, hsum, hT, hspan, hpack, h]
    rw [max_eq_left (by linarith)] at hT
    rcases fourth_zero_clipped_mixed D (u := 7 / 30 - 2 * a) ha (by linarith)
      (by linarith) (by linarith) with h | ⟨h, -⟩
    · linarith only [h, hw, hsum, hpack, hspan, hT, hl]
    · specialize h (by linarith)
      linarith only [h, hw, hsum, hpack, hspan, hT, hu]
  · norm_num at hpack
    rcases le_max_iff.mp hT with hT | hT <;>
      linarith only [ha, hu, hmix, hsum, hT, hspan, hpack]

/-- The upper exterior is incompatible with equality at the fourth join. -/
theorem fourth_profile_zero_upper (D : FourthZeroData U S P a) (ha : 1 / 16 ≤ a) : False := by
  rcases le_or_gt (7 / 90) a with hu | hu
  · exact fourth_zero_two_windows D hu
  have hM := g38_top_quarter D.hP D.hd (by linarith) (by linarith)
  have hT := fourth_zero_physical_six D (by linarith) (by linarith)
  have hsum := fourth_zero_three_windows D
  have hbot : 7 / 30 - 2 * a - a < 7 * P (7 / 30 - 2 * a) := by
    rcases le_max_iff.mp hT with hT | hT <;> linarith
  rcases high_donor D.hP (by linarith) (show a ≤ 7 / 30 - 2 * a by linarith) le_rfl with
    h | ⟨w, d, k, ρ, hp, -, Y⟩
  · linarith
  have hdk : d * k ≤ 6 := by
    by_contra! hn
    have h : (7 : ℝ) ≤ d * k := by exact_mod_cast hn
    linarith only [hbot, Y.packing, Y.span_le, mul_le_mul_of_nonneg_right h hp.le]
  have hd₀ := Y.step_pos
  have hk₀ := Y.parameter_pos
  rcases le_or_gt k 3 with hk | hk
  · have hd' := (Nat.le_mul_of_pos_right d hk₀).trans hdk
    have hd : d ∣ 4620 := by interval_cases d <;> decide
    exact fourth_zero_small_parameter D ha hu.le Y hp hd hk
  have hd₁ : d = 1 := by
    by_contra! h
    have := Nat.mul_le_mul (show 2 ≤ d by omega) (show 4 ≤ k by omega)
    omega
  subst d
  exact unit_parameter D ha hu.le Y hp hk (by omega)

end Erdos361.Reciprocal
