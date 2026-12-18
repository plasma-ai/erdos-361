module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A5.Donor
import Erdos361.UpperBound.Anchors.A5.Small
import Erdos361.UpperBound.Anchors.A5.Terminal
import Erdos361.UpperBound.Anchors.A5.UnitOne
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row14.Donor
import Erdos361.UpperBound.Rows.Row14.DonorUnit
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Shared.DonorShell
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # Row 14: the light donor and the donor shell

On multiples of
30 with the gates of `Row14.heavyDonor`, `W = (1 - 7a)/3`, `r = s₀ - (1 - a)/2` and the shell
vacancy `L = r + e` at `s₀`, a donor mass `p = P(a + W) ≤ W/4` exceeds `2e`. The shell gaps of
`[t, s₀]` and `[t, 1 - a - s₀]` leave the donor in its end intervals; the denser tail has Lev
type `(1,1)`, and translating its triple three times by the other tail and once by `x_n` covers
the target. This is `A5.lightDonor` with the cutoff `37/84` replaced by any `s₀` and `420 ∣ n`
by `30 ∣ n`. With the unit donor and the centred shell it gives `P(s₀) ≤ s₀ - 1/3`
(`Row14.profile_le_shellAt`). At `s₀ = 13/29` this is row 14 on `[4/9, 11/24]` for
`5/42 ≤ a ≤ 1/7`, and at `s₀ = 1/3 + B(s)` it bounds `P(s)` on the strips. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row14

open Shared A5

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s₀ : ℝ}

set_option maxHeartbeats 1000000 in
/-- **The light donor.** On multiples of 30, under the gates of `Row14.heavyDonor`, excess at
`s₀` and a donor mass `p = P(a + W) ≤ W/4` are incompatible. -/
theorem lightDonor (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n)
    (hs₀ : 37 / 84 ≤ s₀) (hs₁ : s₀ ≤ 11 / 24) (hH : 5 * a ≤ 2 - 3 * s₀)
    (hW8 : 13 - 24 * s₀ ≤ 19 * a) (hgap : 7 - 9 * s₀ < 25 * a) (hm : s₀ - 1 / 3 < P s₀)
    (hp : P (a + (1 - 7 * a) / 3) ≤ (1 - 7 * a) / 12) : False := by
  classical
  have hl := hP.le_atTop
  have ha : 0 < a := by linarith
  have hL := donorShell_lt hP h30 (by linarith) (by linarith) hm
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  have hrefl := reflectedShell_minimum hP ha 1 (t := (1 + 2 * a) / 3) (s := s₀)
    (by linarith) (by linarith)
  have hrefl₀ := reflectedShell_minimum hP ha 1 (t := 1 - a - s₀) (s := s₀)
    (by linarith) (by linarith)
  push_cast at hrefl hrefl₀
  have hr : P s₀ - P ((1 + 2 * a) / 3) ≤ (1 - 7 * a) / 6 :=
    hrefl.trans (max_le (by linarith) (by linarith))
  have hr₀ : P s₀ - P (1 - a - s₀) ≤ s₀ - (1 - a) / 2 :=
    hrefl₀.trans (max_le (by linarith) (by linarith))
  set W := (1 - 7 * a) / 3 with hW
  set p := P (a + W) with hpdef
  -- The shell vacancy is `L = r + e` with `0 ≤ e < p/2`.
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = s₀ - (1 + 2 * a) / 3 - P s₀ +
      P ((1 + 2 * a) / 3) - (s₀ - (1 - a) / 2) := ⟨_, rfl⟩
  have hfloor (c : ℝ) (hc : 0 ≤ c) : Tendsto (fun n : ℕ => (⌊c * n⌋₊ : ℝ) / n) U (𝓝 c) :=
    tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le hc))
  -- The shell gaps of `[t, s]` and `[t, 1 - a - s]` leave the donor in its end intervals.
  have hgap₁ := (shellGap U S P a _ _ ((1 + 2 * a) / 3) (s₀) hP (hfloor _ (by linarith))
    (hfloor _ (by linarith)) (by linarith)).2
  have hgap₂ := (shellGap U S P a _ _ ((1 + 2 * a) / 3) (1 - a - s₀) hP
    (hfloor _ (by linarith)) (hfloor _ (by linarith)) (by linarith)).2
  have hforb (z : ℕ → ℕ) (ζ : ℝ) (hz : ∀ᶠ n in U, z n ∈ S n)
      (hzl : Tendsto (fun n => (z n : ℝ) / n) U (𝓝 ζ)) (h₁ : a + 2 * e < ζ)
      (h₂ : ζ < a + W - 2 * e) : False := by
    rcases lt_or_ge ζ (a + W - 2 * (s₀ - (1 - a) / 2) - 2 * e) with h | h
    · exact hgap₁ z ζ hz hzl ⟨by linarith, by linarith⟩
    · exact hgap₂ z ζ hz hzl ⟨by linarith, by linarith⟩
  -- The profile is flat between the end intervals; each tail holds mass in `(0, 2e]`.
  have hflat := (exclusion U S P (a + 2 * e) (a + W - 2 * e) hP.toIsProfile hP.omits
    fun z ζ h₁ h₂ hz hzl => (hforb z ζ hz hzl h₁ h₂).elim).2
  have hmid := profile_le_of_flat hP.toIsProfile (c := a + W / 2) (by linarith) hflat
    (by linarith)
  have hend := profile_le_of_flat hP.toIsProfile (c := a + W - 2 * e) (by linarith) hflat
    (by linarith)
  rw [max_eq_left (by linarith)] at hmid hend
  have hlip₁ := profile_sub_le hP.toIsProfile (show a ≤ a + 2 * e by linarith)
  have hlip₂ := profile_sub_le hP.toIsProfile (show a + W - 2 * e ≤ a + W by linarith)
  have hmono := profile_monotone hP.toIsProfile (show a + 2 * e ≤ a + W / 2 by linarith)
  set β₀ := P (a + W / 2) with hβ₀
  have hβpos : 0 < β₀ := by linarith
  have hγpos : 0 < p - β₀ := by linarith
  -- The lower tail: the prefix through `a + W/2`, with top `y₁` of scale `ξ ≤ a + 2e`.
  obtain ⟨y₁, ξ, haξ, hξW, hPξ, hy₁lim, -, hy₁mem⟩ :=
    exists_prefixTop hP (s := a + W / 2) (by linarith) hβpos
  have hy₁S : ∀ᶠ n in U, y₁ n ∈ S n := hy₁mem.mono fun n hn => (mem_prefixMembers.mp hn.2.1).2
  have hξe : ξ ≤ a + 2 * e := by
    by_contra! h
    exact hforb y₁ ξ hy₁S hy₁lim h (by linarith)
  have hβξ := profile_sub_le hP.toIsProfile haξ
  -- The upper tail `Hi n = S n ∩ (⌊(a + W/2) n⌋, ⌊(a + W) n⌋]`, with top `y n`.
  obtain ⟨y, b, -, hbW, -, hylim, -, hymem⟩ :=
    exists_prefixTop hP (s := a + W) (by linarith) (by linarith)
  obtain ⟨Hi, hHi⟩ : ∃ Hi : ℕ → Finset ℕ, ∀ n, Hi n =
      (Finset.Ioc ⌊(a + W / 2) * n⌋₊ ⌊(a + W) * n⌋₊).filter (· ∈ S n) := ⟨_, fun _ => rfl⟩
  have hHiS (n : ℕ) {z : ℕ} (hz : z ∈ Hi n) :
      ⌊(a + W / 2) * n⌋₊ < z ∧ z ≤ ⌊(a + W) * n⌋₊ ∧ z ∈ S n := by
    rw [hHi n, Finset.mem_filter, Finset.mem_Ioc] at hz
    exact ⟨hz.1.1, hz.1.2, hz.2⟩
  have hHicard : Tendsto (fun n => ((Hi n).card : ℝ) / n) U (𝓝 (p - β₀)) := by
    refine ((hP.tendsto (a + W)).sub (hP.tendsto (a + W / 2))).congr fun n => ?_
    have hle : ⌊(a + W / 2) * n⌋₊ ≤ ⌊(a + W) * n⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
    have h := congrArg (fun k : ℕ => (k : ℝ)) (semigroupPrefixCard_eq_add (S n) hle)
    push_cast at h
    change (semigroupPrefixCard (S n) ⌊(a + W) * n⌋₊ : ℝ) / n -
      (semigroupPrefixCard (S n) ⌊(a + W / 2) * n⌋₊ : ℝ) / n = _
    rw [h, hHi n]
    ring
  have hHine : ∀ᶠ n in U, (Hi n).Nonempty := by
    filter_upwards [hHicard.eventually (lt_mem_nhds hγpos)] with n hn
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero, zero_div] at hn
    exact lt_irrefl _ hn
  -- Its least point `μ n` has a scale `μ ≥ a + W - 2e`.
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℕ → ℕ, ∀ n, μ n = if hn : (Hi n).Nonempty then (Hi n).min' hn else 0 :=
    ⟨_, fun _ => rfl⟩
  have hμmem : ∀ᶠ n in U, μ n ∈ Hi n ∧ ∀ z ∈ Hi n, μ n ≤ z := by
    filter_upwards [hHine] with n hn
    simp only [hμdef n, dite_eq_left hn]
    exact ⟨(Hi n).min'_mem hn, fun z hz => (Hi n).min'_le z hz⟩
  obtain ⟨μ₀, -, -, hμlim⟩ := boundedTendsto U (fun n => (μ n : ℝ) / n) 0 1 (by
    filter_upwards [hμmem, hl (eventually_gt_atTop 0)] with n hn hpos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
    obtain ⟨-, hμW, -⟩ := hHiS n hn.1
    have hWn : ⌊(a + W) * n⌋₊ ≤ n := Nat.floor_le_of_le (by nlinarith)
    have : (μ n : ℝ) ≤ n := by exact_mod_cast hμW.trans hWn
    exact ⟨by positivity, (div_le_one hn').mpr this⟩)
  have hμS : ∀ᶠ n in U, μ n ∈ S n := hμmem.mono fun n hn => (hHiS n hn.1).2.2
  have hμW2 : a + W / 2 ≤ μ₀ := by
    refine le_of_tendsto_of_tendsto (hfloor _ (by linarith)) hμlim ?_
    filter_upwards [hμmem, hl (eventually_gt_atTop 0)] with n hn hpos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
    have : (⌊(a + W / 2) * n⌋₊ : ℝ) ≤ μ n := by exact_mod_cast (hHiS n hn.1).1.le
    exact div_le_div_of_nonneg_right this hn'.le
  have hμe : a + W - 2 * e ≤ μ₀ := by
    by_contra! h
    exact hforb μ μ₀ hμS hμlim (by linarith) h
  have hHiC : ∀ᶠ n in U, μ n ∈ Hi n ∧ y n ∈ Hi n ∧ Hi n ⊆ Finset.Icc (μ n) (y n) ∧
      ∀ c ∈ Hi n, c ∈ S n := by
    filter_upwards [hμmem, hymem] with n hμn hyn
    have hle (z : ℕ) (hz : z ∈ Hi n) : z ≤ y n := by
      obtain ⟨hz₁, hz₂, hz₃⟩ := hHiS n hz
      exact (Finset.mem_Icc.mp (hyn.2.2 (mem_prefixMembers.mpr ⟨⟨by omega, hz₂⟩, hz₃⟩))).2
    have hyH : y n ∈ Hi n := by
      obtain ⟨⟨-, hyW⟩, hyS⟩ := mem_prefixMembers.mp hyn.2.1
      rw [hHi n, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨((hHiS n hμn.1).1.trans_le (hle _ hμn.1)), hyW⟩, hyS⟩
    exact ⟨hμn.1, hyH, fun z hz => Finset.mem_Icc.mpr ⟨hμn.2 z hz, hle z hz⟩,
      fun z hz => (hHiS n hz).2.2⟩
  have hspan : Tendsto (fun n => ((y n - μ n : ℕ) : ℝ) / n) U (𝓝 (b - μ₀)) := by
    refine (hylim.sub hμlim).congr' ?_
    filter_upwards [hHiC] with n hn
    rw [Nat.cast_sub (Finset.mem_Icc.mp (hn.2.2.1 hn.1)).2, sub_div]
  -- The upper tail's mass is at most its span.
  have hγb : p - β₀ ≤ b - μ₀ := by
    have h1n := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl
    have hlim := hspan.add h1n
    rw [add_zero] at hlim
    refine le_of_tendsto_of_tendsto hHicard hlim ?_
    filter_upwards [hHiC, hl (eventually_gt_atTop 0)] with n hn hpos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
    have h₁ := Finset.card_le_card hn.2.2.1
    rw [Nat.card_Icc] at h₁
    have hμy := (Finset.mem_Icc.mp (hn.2.2.1 hn.1)).2
    have h₂ : ((Hi n).card : ℝ) ≤ ((y n - μ n : ℕ) : ℝ) + 1 := by
      have : (((Hi n).card : ℕ) : ℝ) ≤ ((y n - μ n + 1 : ℕ) : ℝ) := by
        exact_mod_cast h₁.trans_eq (by omega)
      push_cast at this ⊢
      linarith
    rw [← add_div]
    exact div_le_div_of_nonneg_right h₂ hn'.le
  -- The affine facts used below.
  have hpe : 2 * e < p := by linarith only [he, hL, hp, hW, hW8]
  have hβe : β₀ ≤ 2 * e := by linarith only [hmid, hlip₁, hzero]
  have hγe : b - μ₀ ≤ 2 * e := by linarith only [hbW, hμe]
  have hξa : β₀ ≤ ξ - a := by linarith only [hβξ, hPξ, hzero, hβ₀]
  have hone : 7 * a + 3 * W = 1 := by linarith only [hW]
  rcases le_total (p - β₀) β₀ with hden | hden
  · -- The lower tail is denser: its triple fills an interval, translated by the upper tail.
    obtain ⟨y', b', d, j, ρ, -, hb'W, -, hd, hj, hlo', hhi', hb'lim, hy'S, -, -, hblock'⟩ :=
      prefixLevBlock hP (t := a + W / 2) (by linarith) hβpos
    have hb'e : b' ≤ a + 2 * e := by
      by_contra! h
      exact hforb y' b' hy'S hb'lim h (by linarith)
    have hdj : d * j < 2 := by
      by_contra! h
      have h' : (2 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
      nlinarith [mul_le_mul_of_nonneg_right h' hβpos.le]
    obtain rfl : d = 1 := by have := Nat.le_mul_of_pos_right d hj; omega
    obtain rfl : j = 1 := by have := Nat.le_mul_of_pos_left j hd; omega
    push_cast at hlo' hhi'
    obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock' 3 (by norm_num)
    push_cast at hA hZ
    refine translates_false hP ha hA hZ (hfill.mono fun n hn z => hn z (Subsingleton.elim _ _))
      hHiC hHicard hμlim hylim ?_ ?_ ?_ ?_
    · linarith only [hlo', ha]
    · linarith only [hγe, hb'e, hden, hpe, hγpos, hβ₀]
    · linarith only [hγb, hbW, hb'e, hβe, hpe, hone, hβ₀]
    · linarith only [hlo', hγb, hμe, hpe, hone, hβ₀]
  · -- The upper tail is denser: its triple fills an interval, translated by the lower tail.
    obtain ⟨d, j, ρ, hd, hj, hdw, hjw, -, -, -, hfill, hlim⟩ :=
      levLimitingBlock U Hi μ y (p - β₀) μ₀ (b - μ₀) hl
        (hHiC.mono fun n hn => ⟨hn.1, hn.2.1, hn.2.2.1⟩) hHicard hγpos hμlim hspan
    have hw2 : (b - μ₀) / (p - β₀) < 2 := by
      rw [div_lt_iff₀ hγpos]
      linarith only [hγe, hpe, hden]
    have hd1 : d = 1 := by
      rcases Nat.lt_or_ge d 2 with h | h
      · omega
      · have h' : (2 : ℝ) ≤ d := by exact_mod_cast h
        linarith only [h', hdw, hw2]
    have hj1 : j = 1 := by
      rcases Nat.lt_or_ge j 2 with h | h
      · omega
      · have h' : (2 : ℝ) ≤ j := by exact_mod_cast h
        linarith only [h', hjw, hw2]
    subst hd1
    subst hj1
    have hA := (hlim 3).1
    have hZ := (hlim 3).2.congr fun n => (sub_div _ _ _).symm
    push_cast at hA hZ
    refine translates_false hP ha hA hZ ?_
      (C := fun n => prefixMembers (S n) ⌊(a + W / 2) * n⌋₊) (l := fun n => leastPositive (S n))
      (h := y₁) (hy₁mem.mono fun n hn => ⟨hn.1, hn.2.1, hn.2.2,
        fun c hc => (mem_prefixMembers.mp hc).2⟩) (hP.tendsto (a + W / 2)) hP.scale hy₁lim
      ?_ ?_ ?_ ?_
    rotate_left
    · linarith only [hγb, hμW2, hW, ha, hH, hs₀]
    · linarith only [hξe, hγe, hden, hpe, hβpos, hβ₀]
    · linarith only [hγb, hbW, hγpos, hone]
    · linarith only [hξa, hμe, hγb, hpe, hone, hβ₀]
    filter_upwards [hfill 3 (by norm_num), hHiC] with n hn hHn z hA' hZ'
    have hA'' : 3 * μ n + 1 * levEndpoint ((y n - μ n) / 1) (Hi n).card ≤ z := by
      exact_mod_cast hA'
    have hZ'' : z + 1 * levEndpoint ((y n - μ n) / 1) (Hi n).card ≤ 3 * y n := by
      have : ((z + 1 * levEndpoint ((y n - μ n) / 1) (Hi n).card : ℕ) : ℝ) ≤
          ((3 * y n : ℕ) : ℝ) := by
        push_cast at hZ' ⊢
        linarith
      exact_mod_cast this
    exact mem_of_mem_nsmul hHn.2.2.2 (hn z (Subsingleton.elim _ _) hA'' hZ'')


/-- **The donor shell.** On multiples of 30 with `37/84 ≤ s₀ ≤ 11/24`, `1/9 ≤ a ≤ 1/7` and the
gates `19a ≥ 13 - 24s₀` (`W ≤ 8r`), `25a > 7 - 9s₀` (the purity height above the donor) and
`11a ≥ 8 - 15s₀` (`W ≤ 5ℓ/3`), `P(s₀) ≤ s₀ - 1/3`. -/
theorem profile_le_shellAt (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n)
    (hs₀ : 37 / 84 ≤ s₀) (hs₁ : s₀ ≤ 11 / 24) (ha₁ : 1 / 9 ≤ a) (ha₂ : a ≤ 1 / 7)
    (hW8 : 13 - 24 * s₀ ≤ 19 * a) (hgap : 7 - 9 * s₀ < 25 * a) :
    P s₀ ≤ s₀ - 1 / 3 := by
  rcases le_total (5 * a) (2 - 3 * s₀) with hH | hH
  · by_contra! hm
    rcases le_or_gt (P (a + (1 - 7 * a) / 3)) ((1 - 7 * a) / 12) with hp | hp
    · exact lightDonor hP h30 hs₀ hs₁ hH hW8 hgap hm hp
    · exact unitDonor hP h30 hs₀ hs₁ hH hW8 hgap hm hp
  · exact profile_le_donorCentered hP h30 ha₁ ha₂ hH

/-- **Row 14 near one half from `5/42` to `1/7`**. On multiples of 30 with `s ∈ [4/9, 11/24]`
and `5/42 ≤ a ≤ 1/7`, the donor shell at `13/29` gives `P(s) ≤ (3s - 1/2)/7`. -/
theorem profile_le_donor {s : ℝ} (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n)
    (hlo : 4 / 9 ≤ s) (hhi : s ≤ 11 / 24) (ha₁ : 5 / 42 ≤ a) (ha₂ : a ≤ 1 / 7) :
    P s ≤ (3 * s - 1 / 2) / 7 := by
  have h := profile_le_shellAt (s₀ := 13 / 29) hP h30 (by norm_num) (by norm_num) (by linarith)
    ha₂ (by linarith) (by linarith)
  rcases le_total s (13 / 29) with hs | hs
  · have := profile_monotone hP.toIsProfile hs
    linarith
  · have := profile_sub_le hP.toIsProfile hs
    linarith

/-- **Row 14 by the donor shell at `1/3 + B`.** On multiples of 30 with `s ∈ [5/12, 11/24]`,
`1/9 ≤ a ≤ 1/7` and the gates of `profile_le_shellAt` at `s₀ = 1/3 + B`, where
`B = (3s - 1/2)/7`, `P(s) ≤ P(s₀) ≤ B`. -/
theorem profile_le_donorShell {s : ℝ} (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n)
    (hlo : 5 / 12 ≤ s) (hhi : s ≤ 11 / 24) (ha₁ : 1 / 9 ≤ a) (ha₂ : a ≤ 1 / 7)
    (hW8 : 13 - 24 * (1 / 3 + (3 * s - 1 / 2) / 7) ≤ 19 * a)
    (hgap : 7 - 9 * (1 / 3 + (3 * s - 1 / 2) / 7) < 25 * a) : P s ≤ (3 * s - 1 / 2) / 7 := by
  have h := profile_le_shellAt hP h30 (by linarith) (by linarith) ha₁ ha₂ hW8 hgap
  have := profile_monotone hP.toIsProfile (show s ≤ 1 / 3 + (3 * s - 1 / 2) / 7 by linarith)
  linarith

end Erdos361.Row14
