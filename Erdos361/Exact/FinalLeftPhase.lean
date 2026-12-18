module

public import Erdos361.Exact.FinalLeftDonor
import all Erdos361.Exact.FinalDonor14Rows
import all Erdos361.UpperBound.Rows.Row6.O2LeftPhase
import Erdos361.Exact.FinalPair
import Erdos361.UpperBound.Rows.Row6.O2HeavyDonor
import Erdos361.UpperBound.Rows.Row6.O2SoftFloor
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Reduction to the strict left and boundary word inequalities -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row6 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

set_option maxHeartbeats 1200000 in
/-- A nonpositive surplus forces the boundary case. A positive surplus gives the
slope, width and density restrictions of the two left certificate families. -/
theorem final_left_reduction (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 4633 / 50000 ≤ a) (ha₂ : a ≤ 2 / 21)
    (hm : P (37 / 84) = 3 / 28)
    (boundary : a = 2 / 21 → ∀ D : O2Donor U S P a, D.d = 1 →
      (D.k = 4 ∨ D.k = 3 ∧ D.b - a = 4 * P (37 / 84 - 3 * a)) →
      3 / 28 - a ≤ P (37 / 84 - 3 * a) → WindowPairCap P a →
      D.b - a < 5 * P (37 / 84 - 3 * a) → False)
    (four : ∀ {p w : ℝ}, O2LeftRows P a p w → O2LeftGates 4 a p w →
      a ≤ 59 / 624 → P (37 / 84) < 3 / 28)
    (five : ∀ {p w : ℝ}, O2LeftRows P a p w → O2LeftGates 5 a p w →
      a ≤ 77 / 816 → P (37 / 84) < 3 / 28) : False := by
  let p := P (37 / 84 - 3 * a)
  let δ := P (37 / 84) - p - a
  have ha : 0 < a := by linarith
  have hcap := final_leastWindowPairCap hP hclass hm (by linarith)
  have ht := final_left_trimmed hP hclass ha₁ ha₂ hm.ge
  have hmass : (37 / 84 - 4 * a) / 8 < p := by
    have h := profile_monotone hP.toIsProfile (show 1 / 4 - a ≤ 37 / 84 - 3 * a by linarith)
    dsimp only [p]
    linarith
  have hp : 0 < p := by linarith
  obtain ⟨D⟩ := exists_o2Donor hP (by linarith) hp
  have hd8 : D.d < 8 := by
    by_contra! hd
    have hdk : 8 ≤ D.d * D.k := hd.trans (Nat.le_mul_of_pos_right D.d D.k_pos)
    have hdk' : (8 : ℝ) ≤ (D.d : ℝ) * D.k := by exact_mod_cast hdk
    have hspan := (mul_le_mul_of_nonneg_right hdk' hp.le).trans D.span
    change 8 * p ≤ D.b - a at hspan
    linarith [D.b_le]
  obtain ⟨hd, hw₀, hk⟩ := final_left_types hP hclass ha₁ ha₂ D.toPrefixDonor
    D.span_hi (D.smallStep hP hd8) hm.ge
  change D.d = 1 at hd
  change 4 * p ≤ D.b - a at hw₀
  change (D.k = 3 ∧ a = 2 / 21) ∨ D.k = 4 ∨ D.k = 5 ∧ 1 ≤ D.toPrefixDonor.left 10 at hk
  have hspan := D.span
  have hhi := D.span_hi
  by_cases hδ : 0 < δ
  swap
  · have hf : 3 / 28 - a ≤ p := by dsimp [δ] at hδ; linarith
    have hu := final_left_kr4 hP hclass ha₁ ha₂ D hd hcap rfl hf hw₀
    change P (37 / 84) ≤ -(28 / 15) * a + (7 / 10) * (37 / 84) +
      p / 10 - 13 * (D.b - a) / 30 at hu
    have hw₅ : D.b - a < 5 * p := by linarith
    rcases hk with ⟨h, he⟩ | h | ⟨h, -⟩
    · norm_num [hd, h] at hhi
      exact boundary he D hd (.inr ⟨h, le_antisymm (sub_le_iff_le_add.mpr hhi) hw₀⟩) hf hcap hw₅
    · have he : a = 2 / 21 := by
        by_contra hn
        have hR : 1 < 8 * a + 20 * p := by linarith [ha₂.lt_of_ne hn]
        have hL := left_eight_of_right hP D hd h hR
        norm_num [A10.PrefixDonor.left, hd, h] at hL
        change 1 ≤ 8 * a + 8 * (D.b - a) - 20 * p at hL
        linarith
      exact boundary he D hd (.inl h) hf hcap hw₅
    · norm_num [hd, h] at hspan
      exact hw₅.not_ge hspan
  have hsoft := o2_profile_le_soft_donor hP hclass ha₁ ha₂ D.b_ge D.b_le
    (D.smallStep hP hd8)
  have hw : 1 + 4 * a - 3 * (37 / 84) < D.b - a := by
    by_contra! h
    rw [max_eq_left (by linarith)] at hsoft
    dsimp [δ, p] at hδ
    linarith
  rw [max_eq_right (by linarith)] at hsoft
  have hk' : D.k = 4 ∨ D.k = 5 := by
    rcases hk with ⟨-, he⟩ | h | ⟨h, -⟩
    · linarith [D.b_le]
    · exact .inl h
    · exact .inr h
  have h420 : ∀ᶠ n in U, 420 ∣ n := hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  let H : ℝ := 5 * a - 9 / 28 + 8 * δ
  let L : ℝ := 1 / 4 - a
  have hSlope : T7.SlopeUpTo P (1 / 8) H :=
    o2_left_slope_of_excess hP h420 ha₁ ha₂ hδ (by dsimp [δ, p]; ring)
  have hfloor : a - 1 / 12 ≤ P L := by
    have h := ht
    change P (37 / 84) ≤ P L - a + 4 / 21 at h
    linarith
  have haH : a ≤ H := by dsimp [H]; linarith
  have haL : a ≤ L := by dsimp [L]; linarith
  have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale a le_rfl
  have hHL : H < L := by
    by_contra! h
    have hL := hSlope a L ha.le haL h
    rw [hzero, sub_zero] at hL
    dsimp [L] at hL
    linarith
  have hpH := hSlope a H ha.le haH le_rfl
  rw [hzero, sub_zero] at hpH
  have hwpos : 0 < D.b - a := by linarith only [hw, ha₁]
  have hspanHi₄ (h₄ : D.k = 4) : D.b - a ≤ 5 * p := by
    have h := D.span_hi
    norm_num [hd, h₄] at h
    exact sub_le_iff_le_add.mpr h
  have hspanHi : D.b - a ≤ 6 * p := by
    rcases hk' with h₄ | h₅
    · linarith only [hspanHi₄ h₄, hwpos]
    · have h := D.span_hi
      norm_num [hd, h₅] at h
      exact sub_le_iff_le_add.mpr h
  have hHb : H < D.b := by
    by_contra! h
    have hb := hSlope a D.b ha.le D.b_ge h
    rw [hzero, sub_zero, ← D.mass_eq] at hb
    change p ≤ (1 / 8) * (D.b - a) at hb
    linarith only [hb, hspanHi, hwpos]
  have hdensity : 15 / 32 - 7 * a / 2 ≤ 6 * p + (D.b - a) := by
    have hb := profile_sub_le hP.toIsProfile hHb.le
    rw [← D.mass_eq] at hb
    change p - P H ≤ D.b - H at hb
    dsimp [H, δ] at hb
    have hPcap := hpH
    dsimp [H, δ] at hPcap
    linarith only [hb, hPcap, hm]
  have hsite := profile_sub_le hP.toIsProfile hHL.le
  have hup : P L ≤ 17 / 32 - 11 * a / 2 - 7 * δ := by
    dsimp [H, L] at hpH hsite
    linarith only [hpH, hsite]
  have hKR := o2_kr5_donor_bound hP hclass (by linarith) (by linarith)
    (show a < D.b by linarith) D.b_le (D.actualPeriod ha) D.mass_eq.symm
    (D.smallStep hP hd8) hcap
  rw [max_eq_left (by linarith only [hw, ha₁])] at hKR
  have rows : O2LeftRows P a p (D.b - a) := by
    refine ⟨FinalDonor14.interval hP hclass (by linarith) D hd hp (by linarith) hcap,
      hSlope.anti (by dsimp [H]; linarith), ?_⟩
    linarith
  have gates (hblock : 1 ≤ D.toPrefixDonor.left (2 * D.k)) :
      O2LeftGates D.k a p (D.b - a) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hdensity, hmass.le⟩
    · dsimp [p]; linarith
    · linarith
    · simpa only [hd, Nat.cast_one, one_mul] using hspan
    · simpa only [hd, Nat.cast_one, one_mul] using hhi
    · linarith [D.b_le]
    · simpa only [A10.PrefixDonor.left, Nat.cast_mul, Nat.cast_ofNat, hd,
        Nat.cast_one, mul_one] using hblock
    · linarith
  rcases hk' with h | h
  · have hR : 1 < 8 * a + 20 * p := by linarith only [hdensity, hspanHi₄ h, ha₁]
    have g := gates (by simpa [h] using left_eight_of_right hP D hd h hR)
    norm_num [h] at g
    exact hm.ge.not_gt (four rows g (by linarith))
  · have h₁₀ : 1 ≤ D.toPrefixDonor.left 10 := by
      rcases hk with ⟨h₃, -⟩ | h₄ | h₅
      · omega
      · omega
      · exact h₅.2
    have g := gates (by simpa [h] using h₁₀)
    norm_num [h] at g
    norm_num [hd, h] at hspan
    change 5 * p ≤ D.b - a at hspan
    have hδ₅ : (2 / 21 - a) / 5 ≤ δ := by
      dsimp [δ]
      linarith [D.b_le]
    exact hm.ge.not_gt (five rows g (by linarith only [hfloor, hup, hδ₅]))

end Erdos361.Reciprocal
