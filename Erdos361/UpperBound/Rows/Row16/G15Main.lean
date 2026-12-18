module

public import Erdos361.UpperBound.Rows.Row16.G15Small
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.Rows.Row16.G15RankLarge
import Erdos361.UpperBound.Rows.Row16.G15RankUnit
import Erdos361.UpperBound.Rows.Row16.G15SaturatedSmall
import Erdos361.UpperBound.Rows.T2.ActualHalfPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The full G15 cutoff strip of Row 16 -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Row16

/-- A saturated doubled pair with tails by `1-2*s` bounds the profile. -/
theorem g15_saturated_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n : ℕ in U, 60 ∣ n)
    (hs₀ : 11 / 40 ≤ s) (hs₁ : s ≤ 19 / 60) : G15SaturatedCap (U := U) S P s := by
  intro e b C he ho hno _ hC₀ hcard hmiss hb htail
  have hs₂ : s ≤ 1 / 2 := by linarith only [hs₁]
  by_cases he₇ : e = 7
  · subst e
    exact g15_saturated_seven_profile hP hs₀ hs₂ hb hC₀ hcard hmiss htail
  by_cases he₉ : e = 9
  · subst e
    exact g15_saturated_nine_profile hP h60 hs₀ hs₂ hb hC₀ hcard hmiss htail
  have he₁₁ : 11 ≤ e := by obtain ⟨k, hk⟩ := ho; omega
  by_cases hlarge : 43 ≤ e
  · exact (g15_profile_le_rankLarge hP h60 hlarge hs₀ hs₁ hb hC₀ hcard hmiss htail).le
  exact (g15_profile_le_rankFinite hP h60 he₁₁ (lt_of_not_ge hlarge) ho hno
    hs₀ hs₁ hb hC₀ hcard hmiss htail).le

/-- The Row 16 ramp holds on the lower G15 strip at every scale. -/
theorem g15_lower_scaled {s : ℝ} (hs₀ : 11 / 40 ≤ s) (hs₁ : s ≤ 7 / 24) :
    ScaledPrefixBound 60 s ((2 * s - 1 / 6) / 7) 0 s :=
  g15_lower_scaled_of_saturated hs₀ hs₁ fun _ _ _ _ hP h60 =>
    g15_saturated_cap hP h60 hs₀ (hs₁.trans (by norm_num))

/-- The Row 16 ramp holds on the upper G15 strip at every scale. -/
theorem g15_upper_scaled {s : ℝ} (hs₀ : 7 / 24 ≤ s) (hs₁ : s ≤ 8 / 27) :
    ScaledPrefixBound 60 s ((2 * s - 1 / 6) / 7) 0 s :=
  g15_upper_scaled_of_saturated hs₀ hs₁ fun _ _ _ _ hP h60 =>
    g15_saturated_cap hP h60 ((by norm_num : (11 / 40 : ℝ) ≤ 7 / 24).trans hs₀)
      (hs₁.trans (by norm_num))

/-- G15 proves the ramp on its whole cutoff interval, including the join. -/
theorem g15_scaled {s : ℝ} (hs₀ : 11 / 40 ≤ s) (hs₁ : s ≤ 8 / 27) :
    ScaledPrefixBound 60 s ((2 * s - 1 / 6) / 7) 0 s := by
  by_cases h : s ≤ 7 / 24
  · exact g15_lower_scaled hs₀ h
  · exact g15_upper_scaled (le_of_not_ge h) hs₁

/-- Under row excess, an arbitrary positive actual period admits the ordinary
half-pair bound whenever both the doubled-word and the physical-tail budgets fit. -/
theorem halfPairCap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a Y s u v : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a)
    (h60 : ∀ᶠ n : ℕ in U, 60 ∣ n) (hs₀ : 11 / 40 ≤ s) (hs₁ : s ≤ 19 / 60)
    (hy : IsActualPeriod U S y Y) (hu : 0 ≤ u) (huv : u ≤ v)
    (hbudget : 2 * (u + v) ≤ 1 + Y) (hheight : u + v - 3 * Y / 2 ≤ 1 - 2 * s)
    (hex : (2 * s - 1 / 6) / 7 < P s) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
  by_contra! h
  have hEven : ∀ᶠ n : ℕ in U, Even n := h60.mono fun _ hn =>
    even_iff_two_dvd.mpr ((by decide : 2 ∣ 60).trans hn)
  let δ := windowMass P Y u + windowMass P Y v - Y / 2
  have hδ : 0 < δ := sub_pos.mpr h
  have hM : windowMass P Y u + windowMass P Y v = Y / 2 + δ := by dsimp [δ]; ring
  obtain ⟨e, b, A, B, _, _, θ, _, he, hOdd, _, hb, hA₀, hAB, hmiss, _, hcard, _, _, hθ, htail⟩ :=
    saturatedWindowPair_profile hP hEven hy hu huv hbudget hM hδ
  have hno : ¬ e ∣ 60 := by
    intro hd
    obtain ⟨_, hn60, -, hs, -⟩ := (h60.and htail).exists
    exact hs.targetNotDvd (hd.trans hn60)
  have hzero : (0 : ZMod e) ∈ A + B := by
    simpa only [add_zero] using Finset.add_mem_add hA₀ (hAB hA₀)
  have htails (c : ZMod e) (hc : c ∈ A + B) : LabelTail U S e c (1 - 2 * s) := by
    apply labelTail_of_error hP.le_atTop hθ
    filter_upwards [htail] with n hn
    intro z hz hZ
    exact hn.2.2 z (hz.symm ▸ hc) (by
      linarith only [mul_le_mul_of_nonneg_right hheight (Nat.cast_nonneg n), hZ])
  exact hex.not_ge (g15_saturated_cap hP h60 hs₀ hs₁ e b (A + B)
    (A10.seven_le_of_not_dvd_sixty he hno) hOdd hno hb hzero hcard hmiss
    (htail.mono fun _ hn => hn.1) htails)

/-- The ordinary half-pair cap at moving integer cutoffs is uniform in the
relative excess, even when the normalized actual period vanishes. -/
theorem actual_halfPairCap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s δ : ℝ} {y T W : ℕ → ℕ} (hP : StandingProfile U S P a)
    (h60 : ∀ᶠ n : ℕ in U, 60 ∣ n) (hδ : 0 < δ)
    (hs₀ : 11 / 40 ≤ s) (hs₁ : s ≤ 19 / 60) (hex : (2 * s - 1 / 6) / 7 < P s)
    (hy : ∀ᶠ n in U, 0 < y n ∧ y n ∈ S n)
    (hB : ∀ᶠ n : ℕ in U, 2 * (T n + W n) + 1 ≤ n + y n)
    (hheight : ∀ᶠ n : ℕ in U, (T n : ℝ) + W n - 3 * (y n : ℝ) / 2 ≤ (1 - 2 * s) * n) :
    ∀ᶠ n : ℕ in U, ((rowResidues (S n) (y n) (T n)).card : ℝ) +
      (rowResidues (S n) (y n) (W n)).card ≤ (1 / 2 + δ) * (y n : ℝ) := by
  rcases U.em (fun n : ℕ => ((rowResidues (S n) (y n) (T n)).card : ℝ) +
      (rowResidues (S n) (y n) (W n)).card ≤ (1 / 2 + δ) * (y n : ℝ)) with good | bad
  · exact good
  have hb := bad.mono fun _ hn => lt_of_not_ge hn
  obtain ⟨e, b, C, he, ho, hno, hb₀, hC₀, hcard, hmiss, htarget, htail⟩ :=
    T2.actual_halfPair_tail hP h60 hδ hy hB hheight hb
  exact (hex.not_ge (g15_saturated_cap hP h60 hs₀ hs₁ e b C he ho hno hb₀
    hC₀ hcard hmiss htarget htail)).elim

end Erdos361.Row16
