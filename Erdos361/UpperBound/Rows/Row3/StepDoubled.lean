module

public import Erdos361.UpperBound.Anchors.A15.ContractedRank
public import Erdos361.UpperBound.Anchors.A15.TripledWidths
public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.Certificates.Row3Doubled.Cover
import Erdos361.UpperBound.Anchors.A15.DoubledProfile
import Erdos361.UpperBound.Rows.Row3.StepCensus
import Erdos361.UpperBound.Rows.Row3.StepLarge
import Erdos361.UpperBound.Rows.Row3.StepSupports
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-! # Row 3: the step doubled pair

The doubled pair of ranges B and C of row 3: on multiples of `60060`, at scale `a ≥ 11/500`
with excess `P(67/220) > 3/55`, for an actual step of scale `Y ≥ 11/500` and cutoffs with
`2(u + v) ≤ 1 + Y`, `Z_Y(u) + Z_Y(v) ≤ Y/2`. A violation contracts to an odd order `d ≥ 9`
with `d ∤ 60060` and a tail support with full tails from `u + v - 3Y/2 ≤ 1/2 - 11/500`
(`A15.exists_contracted_doubled_tails_of_excess`). The orders `d ≥ 251` close by
`step_large_cap`, the orders `9` and `17` by their supports, and the others by the census. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row3

open Shared T6 A15

private theorem nine_targets {k : ℕ} (h₃ : k % 3 = 0) (h₀ : 0 < k) (h₉ : k < 9) :
    k = 3 ∨ k = 6 := by
  omega

private theorem profile_le_of_support_order {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {e : ℕ} (he : e = 9 ∨ e = 17) (hP : StandingProfile U S P a)
    (ha : 11 / 500 ≤ a) (h60060 : ∀ᶠ n : ℕ in U, 60060 ∣ n) (T : Finset (ZMod e)) (b : ZMod e)
    (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e) (hmiss : b ∉ T + T)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ r ∈ T, ProfileTail U S (1 : ZMod e) r (239 / 500)) : P (67 / 220) ≤ 3 / 55 := by
  classical
  have hb₀ : b ≠ 0 := by
    intro hz
    exact hmiss (Finset.mem_add.mpr ⟨0, hT₀, 0, hT₀, by simp [hz]⟩)
  rcases he with rfl | rfl
  · obtain ⟨n, hcn, hbn⟩ := (h60060.and hb).exists
    have hn₃ := Nat.mod_eq_zero_of_dvd ((by decide : 3 ∣ 60060).trans hcn)
    have hres := congrArg ZMod.val hbn
    rw [ZMod.val_natCast] at hres
    have hbmod : b.val % 3 = 0 := by
      rw [← hres, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9), hn₃]
    have hbpos : 0 < b.val := Nat.pos_of_ne_zero fun h => hb₀ ((ZMod.val_eq_zero b).mp h)
    have hblt := b.val_lt
    have hbval := nine_targets hbmod hbpos hblt
    have hbcase : (9, b.val) = (9, 3) ∨ (9, b.val) = (9, 6) ∨ (9, b.val) = (17, 1) := by
      rcases hbval with h | h <;> simp [h]
    have h1 : IsUnit ((1 : ℕ) : ZMod 9) := by simp
    obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP (by norm_num : (0 : ℝ) ≤ 67 / 220) (by decide) h1
    have hmiss' : ((b.val : ℕ) : ZMod 9) ∉ T + T := by
      rwa [ZMod.natCast_zmod_val]
    have htail' : ∀ t ∈ T, ProfileTail U S ((1 : ℕ) : ZMod 9) t (239 / 500) := by
      simpa only [Nat.cast_one] using htail
    have hb' : ∀ᶠ n : ℕ in U, ((1 : ℕ) : ZMod 9) * (n : ZMod 9) = ((b.val : ℕ) : ZMod 9) := by
      simpa only [Nat.cast_one, one_mul, ZMod.natCast_zmod_val] using hb
    exact profile_le_of_step_support (b := b.val) D hP h1 (by decide) (by decide) hE
      (by norm_num) ha (by norm_num) T hT₀ hT hmiss' htail' hb'
      fun _ _ hL hvalid hA => Certificates.Row3Doubled.support_cap hbcase hL hvalid hA
  · have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    have hbunit : IsUnit b := isUnit_iff_ne_zero.mpr hb₀
    let u : ℕ := (b⁻¹).val
    have huval : (u : ZMod 17) = b⁻¹ := ZMod.natCast_zmod_val _
    have hu : IsUnit (u : ZMod 17) := by rw [huval]; exact hbunit.inv
    have hub : (u : ZMod 17) * b = 1 := by rw [huval, ZMod.inv_mul_of_unit _ hbunit]
    let L := T.image (fun r => (u : ZMod 17) * r)
    have hL₀ : 0 ∈ L := Finset.mem_image.mpr ⟨0, hT₀, mul_zero _⟩
    have hL : 2 * L.card + 1 = 17 := by
      rw [show L.card = T.card from
        Finset.card_image_of_injective _ (fun _ _ h => hu.mul_left_cancel h), hT]
    have hmiss' : ((1 : ℕ) : ZMod 17) ∉ L + L := by
      intro ht
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.mp ht
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
      apply hmiss
      refine Finset.mem_add.mpr ⟨r, hr, s, hs, hu.mul_left_cancel ?_⟩
      rw [mul_add, hub, hxy, Nat.cast_one]
    have htail' (r : ZMod 17) (hr : r ∈ L) : ProfileTail U S (u : ZMod 17) r (239 / 500) := by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
      intro ε hε
      filter_upwards [htail t ht ε hε] with n hn z hz hheight
      exact hn z (by simpa only [one_mul] using hu.mul_left_cancel hz) hheight
    have hb' : ∀ᶠ n : ℕ in U, (u : ZMod 17) * (n : ZMod 17) = ((1 : ℕ) : ZMod 17) :=
      hb.mono fun _ hn => by rw [hn, hub, Nat.cast_one]
    obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP (by norm_num : (0 : ℝ) ≤ 67 / 220) (by decide) hu
    exact profile_le_of_step_support (b := 1) D hP hu (by decide) (by decide) hE (by norm_num) ha
      (by norm_num) L hL₀ hL hmiss' htail' hb'
      fun _ _ hL hvalid hA => Certificates.Row3Doubled.support_cap (by simp) hL hvalid hA

/-- **A contracted tail.** On multiples of `60060` at scale `a ≥ 11/500`, an admissible odd
order `d ≥ 9` with `d ∤ 60060`, a contracted tail support `L ∋ 0` of `(d - 1)/2` labels at the
target `b ∉ L + L` and full tails of `L` from `239/500 = 1/2 - 11/500` bound the profile by
`μ = 3/55`. -/
theorem profile_le_of_step_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {d : ℕ} (hP : StandingProfile U S P a) (ha : 11 / 500 ≤ a)
    (h60060 : ∀ᶠ n : ℕ in U, 60060 ∣ n) (hd : 9 ≤ d) (hdq : ¬ d ∣ 60060)
    (L : Finset (ZMod d)) (b : ZMod d) (hL₀ : 0 ∈ L) (hL : 2 * L.card + 1 = d)
    (hmiss : b ∉ L + L) (hc : ContractedTailRanks L b) (hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = b)
    (htail : ∀ r ∈ L, ProfileTail U S (1 : ZMod d) r (239 / 500)) : P (67 / 220) ≤ 3 / 55 := by
  by_cases ha' : a ≤ (67 / 220 : ℝ)
  swap
  · rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (le_of_not_ge ha')]
    norm_num
  have hd₀ : 0 < d := by omega
  have : NeZero d := ⟨hd₀.ne'⟩
  by_cases hsupp : d = 9 ∨ d = 17
  · exact profile_le_of_support_order hsupp hP ha h60060 L b hL₀ hL hmiss hb htail
  have hcap : StepRankCap d := by
    by_cases hlarge : 251 ≤ d
    · exact step_large_cap hlarge
    · push Not at hsupp hlarge
      exact step_census_cap hd hlarge hdq hsupp.1 hsupp.2
  have h1 : IsUnit ((1 : ℕ) : ZMod d) := by simp
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP (by norm_num : (0 : ℝ) ≤ 67 / 220) hd₀ h1
  exact profile_le_of_step_rank_cap D hP hcap hE ha ha' (by norm_num) (by norm_num) L b hL₀ hL hc
    htail h60060 hb

/-- **The step doubled pair**. On multiples of `60060`, at scale `a ≥ 11/500` with
excess `P(67/220) > 3/55`, an actual step of scale `Y ≥ 11/500` and cutoffs `u, v ≥ 0` with
`2(u + v) ≤ 1 + Y` give `Z_Y(u) + Z_Y(v) ≤ Y/2`. -/
theorem step_doubled_pair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y : ℕ → ℕ} {a Y u v : ℝ} (hP : StandingProfile U S P a) (ha : 11 / 500 ≤ a)
    (hy : IsActualPeriod U S y Y) (hY : 11 / 500 ≤ Y) (h60060 : ∀ᶠ n in U, 60060 ∣ n)
    (hexcess : 3 / 55 < P (67 / 220)) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hbudget : 2 * (u + v) ≤ 1 + Y) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
  by_contra! hviol
  have h420 : ∀ᶠ n : ℕ in U, 420 ∣ n :=
    h60060.mono fun _ hn => (by norm_num : 420 ∣ 60060).trans hn
  obtain ⟨d, L, b, θ, hd, -, hL₀, hL, hmiss, hc, hθ, hraw⟩ :=
    exists_contracted_doubled_tails_of_excess hP hy h420 hu hv hbudget hviol
  have hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = b := hraw.mono fun _ hn => hn.2.1
  have hdq : ¬ d ∣ 60060 := by
    intro hdq
    obtain ⟨n, hn, hbn⟩ := (h60060.and hb).exists
    have hz : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff n d).mpr (hdq.trans hn)
    exact hmiss (Finset.mem_add.mpr ⟨0, hL₀, 0, hL₀, by rw [add_zero, ← hbn, hz]⟩)
  have htail (r : ZMod d) (hr : r ∈ L) : ProfileTail U S (1 : ZMod d) r (239 / 500) := by
    intro ε hε
    filter_upwards [hraw, hθ.eventually (gt_mem_nhds hε),
      hP.le_atTop (eventually_gt_atTop 0)] with n hn hθn hn₀
    intro z hz hzH
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
    have herr := (div_lt_iff₀ hnR).mp hθn
    have hstart : u + v - 3 * Y / 2 ≤ (239 / 500 : ℝ) := by linarith only [hbudget, hY]
    have hz' : (z : ZMod d) = r := by simpa only [one_mul] using hz
    exact hn.2.2 z (hz'.symm ▸ hr)
      (by linarith only [hzH, herr, mul_le_mul_of_nonneg_right hstart hnR.le])
  exact (not_le_of_gt hexcess)
    (profile_le_of_step_tail hP ha h60060 hd hdq L b hL₀ hL hmiss hc hb htail)

end Erdos361.Row3
