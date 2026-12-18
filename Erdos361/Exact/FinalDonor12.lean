module

public import Erdos361.UpperBound.General.ShortDonor
public import Erdos361.UpperBound.Rows.Row6.O2DonorFloor
public import Erdos361.UpperBound.Rows.Row6.O1Purity
import Erdos361.Certificates.Cert8A.Rows
import Erdos361.UpperBound.General.TypedRows
public import Erdos361.UpperBound.Rows.Row6.O2DonorData
import Erdos361.UpperBound.Rows.Row6.O2HeavyDonor
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A strict bound for the second parameter at step one -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Row6 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem two_blocks (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 2 / 21 ≤ a) (ha₂ : a ≤ 16 / 147)
    {b : ℝ} (hab : a < b) (hb : b ≤ 37 / 84 - 3 * a) {y : ℕ → ℕ} (hy : IsActualPeriod U S y b)
    (hPb : P b = P (37 / 84 - 3 * a)) (hstep : ∀ c : ℝ, b < c → O1SmallStep U S c)
    (hcap : WindowPairCap P a) (hfloor : 3 / 28 - a ≤ P (37 / 84 - 3 * a))
    (hspan₁ : 2 * P (37 / 84 - 3 * a) ≤ b - a) (hspan₂ : b - a ≤ 3 * P (37 / 84 - 3 * a))
    (h₉ : 9 * a + 5 * (b - a) + 6 * P (37 / 84 - 3 * a) ≤ 1)
    (_h₁₀ : 1 ≤ 10 * a + 4 * (b - a) - 6 * P (37 / 84 - 3 * a)) :
    P (37 / 84) < 3 / 28 := by
  set s : ℝ := 37 / 84 with hs
  set w := b - a with hw
  set p := P (s - 3 * a) with hp
  have ha : 0 < a := by linarith
  have hw₀ : 0 ≤ w := by linarith
  have hw₁ : w ≤ s - 4 * a := by linarith
  have hp₀ : 0 ≤ p := profile_nonneg hP.toIsProfile _
  change P b = p at hPb
  change 3 / 28 - a ≤ p at hfloor
  change 2 * p ≤ w at hspan₁
  change w ≤ 3 * p at hspan₂
  change 9 * a + 5 * w + 6 * p ≤ 1 at h₉
  change 1 ≤ 10 * a + 4 * w - 6 * p at _h₁₀
  have h420 := hclass.mono fun n hn => (by norm_num : 420 ∣ 4620).trans hn
  have hx := leastPositive_actualPeriod hP ha
  have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale a le_rfl
  have hsite (u v : ℝ) : P v - P u ≤ max 0 (v - u) := by
    rcases le_or_gt u v with h | h
    · exact (profile_sub_le hP.toIsProfile h).trans (le_max_right _ _)
    · have hmono := profile_monotone hP.toIsProfile h.le
      linarith [le_max_left 0 (v - u)]
  have hdon₁ : P (a + 2 * w) ≤ p + max 0 (4 * a + 2 * w - s) := by
    have h := hsite (s - 3 * a) (a + 2 * w)
    rw [show a + 2 * w - (s - 3 * a) = 4 * a + 2 * w - s by ring, ← hp] at h
    linarith
  have hdon₂ : P (s - 3 * a - w) ≤ p := profile_monotone hP.toIsProfile (by linarith)
  have hsite₁ : P (a + 2 * w) ≤ P (s - 3 * a + w) := profile_monotone hP.toIsProfile (by linarith)
  have hsite₂ : P (s - 2 * a - w) ≤ P (s - 2 * a) := profile_monotone hP.toIsProfile (by linarith)
  have hsite₃ := hsite (4 * a + 2 * w) s
  rw [show s - (4 * a + 2 * w) = s - 4 * a - 2 * w by ring] at hsite₃
  have hshift₁ := growthLimit hP.toIsProfile hy (h := 1) le_rfl 1
    (bot := 2 * a) (top := s - 2 * a - w) (by linarith) (by linarith)
  have hshift₂ := growthLimit hP.toIsProfile hx (h := 1) le_rfl 2
    (bot := s - 3 * a) (top := s - 3 * a + w) (by linarith) (by linarith)
  have hgrow := growthLimit hP.toIsProfile hx (h := 2) (by norm_num) 0 (top := b) ha.le hab.le
  norm_num at hshift₁ hshift₂ hgrow
  rw [show s - 2 * a - w + b = s - a by linarith, show 2 * a + b = 3 * a + w by linarith] at hshift₁
  rw [show s - 3 * a + w + 2 * a = s - a + w by ring,
    show s - 3 * a + 2 * a = s - a by ring, ← hp] at hshift₂
  rw [hPb, hzero, sub_zero, show 2 * b = 2 * a + 2 * w by linarith] at hgrow
  obtain ⟨-, hLip, -⟩ := windowMassBounds (U : Filter ℕ) S P _ a hP.toIsProfile hx
  have hpair (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hv' : v ≤ (1 + a) / 2) :
      windowMass P a u + windowMass P a v ≤ a / 2 + max 0 (u + v - (1 + a) / 2) := by
    rcases le_or_gt (u + v) ((1 + a) / 2) with h | h
    · have h' := hcap u v hu hv (by linarith)
      linarith [le_max_left 0 (u + v - (1 + a) / 2)]
    · have h' := hcap ((1 + a) / 2 - v) v (by linarith) hv (by linarith)
      have htrim := hLip ((1 + a) / 2 - v) u (by linarith)
      linarith [le_max_right 0 (u + v - (1 + a) / 2)]
  have hpair₁ := hpair (s - a - w) (2 * a + 2 * w) (by linarith) (by linarith) (by linarith)
  have hpair₂ := hpair (s - a - w) (s - 2 * a - w) (by linarith) (by linarith) (by linarith)
  have htriple₁ := o2_trimmed_triple_above_donor hP h420 ha hab (by linarith) hstep hy le_rfl
    (u := s - 2 * a) (v := 4 * a + 2 * w) (w := s) (by linarith) (by linarith) (by linarith)
  have htriple₂ := o2_trimmed_triple_above_donor hP h420 ha hab (by linarith) hstep hy le_rfl
    (u := 3 * a + w) (v := s - a + w) (w := s) (by linarith) (by linarith) (by linarith)
  have hwbudget : w ≤ 1 / 14 - 3 * a / 5 := by
    linarith only [h₉, hfloor]
  have hbudget : 2 * s + a + w ≤ 1 := by
    rw [hs]
    linarith only [ha₂, hwbudget]
  rw [max_eq_left (by linarith only [hbudget, hw])] at htriple₁ htriple₂
  simp only [windowMass] at hpair₁ hpair₂ htriple₁ htriple₂
  rw [show s - a - w - a = s - 2 * a - w by ring,
    show 2 * a + 2 * w - a = a + 2 * w by ring,
    show s - a - w + (2 * a + 2 * w) - (1 + a) / 2 = s + a / 2 + w - 1 / 2 by ring] at hpair₁
  rw [show s - a - w - a = s - 2 * a - w by ring,
    show s - 2 * a - w - a = s - 3 * a - w by ring,
    show s - a - w + (s - 2 * a - w) - (1 + a) / 2 =
      2 * s - 1 / 2 - 7 * a / 2 - 2 * w by ring] at hpair₂
  rw [show s - 2 * a - b = s - 3 * a - w by linarith,
    show 4 * a + 2 * w - b = 3 * a + w by linarith,
    show s - b = s - a - w by linarith, add_zero] at htriple₁
  rw [show 3 * a + w - b = 2 * a by linarith, show s - a + w - b = s - 2 * a by linarith,
    show s - b = s - a - w by linarith, add_zero] at htriple₂
  have hbound : P s ≤ 9 * a / 10 + 3 * w / 5 + p / 5 +
      max 0 (4 * a + 2 * w - s) / 5 + 2 * max 0 (s - 4 * a - 2 * w) / 5 +
      2 * max 0 (s + a / 2 + w - 1 / 2) / 5 + max 0 (2 * s - 1 / 2 - 7 * a / 2 - 2 * w) / 5 := by
    linarith only [hdon₁, hdon₂, hsite₁, hsite₂, hsite₃, hshift₁, hshift₂, hgrow, hpair₁, hpair₂,
      htriple₁, htriple₂, hw]
  have hbase : 9 * a / 10 + 3 * w / 5 + p / 5 ≤ 1 / 10 := by linarith
  have hA : max 0 (4 * a + 2 * w - s) ≤ 1 / 1372 := max_le (by norm_num) (by linarith)
  have hB : max 0 (s - 4 * a - 2 * w) ≤ 1 / 84 := max_le (by norm_num) (by linarith)
  have hC : max 0 (s + a / 2 + w - 1 / 2) ≤ 1 / 588 := max_le (by norm_num) (by linarith)
  have hD : max 0 (2 * s - 1 / 2 - 7 * a / 2 - 2 * w) ≤ 1 / 168 :=
    max_le (by norm_num) (by linarith)
  change P s < 3 / 28
  linarith only [hbound, hbase, hA, hB, hC, hD]

/-- The second parameter is impossible by the ninth and tenth blocks. -/
theorem final_donor_12 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 2 / 21 < a) (ha₂ : a < 5 / 48)
    (D : O2Donor U S P a) (hd : D.d = 1) (hk : D.k = 2)
    (hp : 3 / 28 - a ≤ P (37 / 84 - 3 * a)) (hcap : WindowPairCap P a)
    (hm : 3 / 28 ≤ P (37 / 84)) : False := by
  have hspan₁ := D.span
  have hspan₂ := D.span_hi
  rw [hd, hk] at hspan₁ hspan₂
  norm_num at hspan₁ hspan₂
  have hclass' : ∀ᶠ n : ℕ in U, D.d ∣ n :=
    Filter.Eventually.of_forall fun n => by rw [hd]; exact one_dvd n
  have h₉ := D.toPrefixDonor.no_straddle_of_dvd hP (h := 9)
    (by rw [hk]; norm_num) (by rw [hd]; norm_num) hclass'
  have h₁₀ := D.toPrefixDonor.no_straddle_of_dvd hP (h := 10)
    (by rw [hk]; norm_num) (by rw [hd]; norm_num) hclass'
  have hL : D.toPrefixDonor.left 9 < 1 := by
    norm_num [A10.PrefixDonor.left, hd, hk]
    linarith [D.b_le]
  have hR : 1 < D.toPrefixDonor.right 10 := by
    norm_num [A10.PrefixDonor.right, hd, hk]
    linarith
  have hright := le_of_not_gt fun h => h₉ ⟨hL, h⟩
  have hleft := le_of_not_gt fun h => h₁₀ ⟨h, hR⟩
  norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at hright hleft
  exact hm.not_gt (two_blocks hP hclass ha₁.le (by linarith) (by linarith) D.b_le
    (D.actualPeriod (by linarith)) D.mass_eq.symm (D.smallStep hP (by rw [hd]; norm_num))
    hcap hp (by linarith) (by linarith) (by linarith) (by linarith))


end Erdos361.Reciprocal
