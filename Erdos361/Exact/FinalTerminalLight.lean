module

public import Erdos361.Exact.FinalTerminalTranslate
import Erdos361.UpperBound.Anchors.A5.Basic
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Anchors.A5.Donor
import Erdos361.UpperBound.Anchors.A5.Small
import Erdos361.UpperBound.General.JoinStrips
import Erdos361.UpperBound.Anchors.A5.UnitOne
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Shared.DonorShell
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-!
# Light donors at the terminal cutoff

The two shell gaps leave at most one coordinate between the tails.
Cut on either side of it and use continuity of the profile to show that
the two tails carry all the donor mass.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared A5

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

set_option maxHeartbeats 600000 in
/-- A light donor must fill its lower quarter and have no further mass. -/
theorem final_terminal_light (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₁ : 17 / 133 ≤ a) (ha₂ : a ≤ 19 / 140) (hm : 3 / 28 ≤ P (37 / 84))
    (hp : P (a + (1 - 7 * a) / 3) ≤ (1 - 7 * a) / 12) :
    P (a + (1 - 7 * a) / 12) = (1 - 7 * a) / 12 ∧
      P (a + (1 - 7 * a) / 3) = (1 - 7 * a) / 12 := by
  classical
  set s : ℝ := 37 / 84 with hs
  clear_value s
  have ha : 0 < a := by linarith
  have hL := entry hP h420 (by linarith) (by linarith)
  rw [show (1 - 4 * a) / 3 = a + (1 - 7 * a) / 3 by ring] at hL
  have hl := hP.le_atTop
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  have hrefl := reflectedShell_minimum hP ha 1 (t := (1 + 2 * a) / 3) (s := s)
    (by linarith) (by linarith)
  have hrefl₀ := reflectedShell_minimum hP ha 1 (t := 1 - a - s) (s := s)
    (by linarith) (by linarith)
  push_cast at hrefl hrefl₀
  have hr : P s - P ((1 + 2 * a) / 3) ≤ (1 - 7 * a) / 6 :=
    hrefl.trans (max_le (by linarith) (by linarith))
  have hr₀ : P s - P (1 - a - s) ≤ s - (1 - a) / 2 :=
    hrefl₀.trans (max_le (by linarith) (by linarith))
  set W := (1 - 7 * a) / 3 with hW
  set p := P (a + W) with hpdef
  -- The shell vacancy is `L = r + e` with `0 ≤ e ≤ p/2`.
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = s - (1 + 2 * a) / 3 - P s +
      P ((1 + 2 * a) / 3) - (s - (1 - a) / 2) := ⟨_, rfl⟩
  have hfloor (c : ℝ) (hc : 0 ≤ c) : Tendsto (fun n : ℕ => (⌊c * n⌋₊ : ℝ) / n) U (𝓝 c) :=
    tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le hc))
  -- The shell gaps of `[t, s]` and `[t, 1 - a - s]` leave the donor in its end intervals.
  have hgap₁ := (shellGap U S P a _ _ ((1 + 2 * a) / 3) s hP (hfloor _ (by linarith))
    (hfloor _ (by linarith)) (by linarith)).2
  have hgap₂ := (shellGap U S P a _ _ ((1 + 2 * a) / 3) (1 - a - s) hP
    (hfloor _ (by linarith)) (hfloor _ (by linarith)) (by linarith)).2
  have hleft (z : ℕ → ℕ) (ζ : ℝ) (hz : ∀ᶠ n in U, z n ∈ S n)
      (hzl : Tendsto (fun n => (z n : ℝ) / n) U (𝓝 ζ)) (h₁ : a + 2 * e < ζ)
      (h₂ : ζ < a + W / 2) : False := hgap₁ z ζ hz hzl ⟨by linarith, by linarith⟩
  have hright (z : ℕ → ℕ) (ζ : ℝ) (hz : ∀ᶠ n in U, z n ∈ S n)
      (hzl : Tendsto (fun n => (z n : ℝ) / n) U (𝓝 ζ)) (h₁ : a + W / 2 < ζ)
      (h₂ : ζ < a + W - 2 * e) : False := hgap₂ z ζ hz hzl ⟨by linarith, by linarith⟩
  have hflat₁ := (exclusion U S P (a + 2 * e) (a + W / 2) hP.toIsProfile hP.omits
    fun z ζ h₁ h₂ hz hzl => (hleft z ζ hz hzl h₁ h₂).elim).2
  have hflat₂ := (exclusion U S P (a + W / 2) (a + W - 2 * e) hP.toIsProfile hP.omits
    fun z ζ h₁ h₂ hz hzl => (hright z ζ hz hzl h₁ h₂).elim).2
  have hmid : P (a + W / 3) = P (a + 2 * e) :=
    hP.toIsProfile.eq_of_const (by linarith) hflat₁
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hend (c : ℝ) (hc : a + W / 2 ≤ c) (hc' : c ≤ a + W - 2 * e) :
      P c = P (a + W / 3) :=
    (hP.toIsProfile.eq_of_const (by linarith) hflat₂ ⟨hc, hc'⟩ ⟨le_rfl, by linarith⟩).trans
      (hP.toIsProfile.eq_of_const (by linarith) hflat₁
        ⟨by linarith, le_rfl⟩ ⟨by linarith, by linarith⟩)
  have hcut := hend (a + 2 * W / 3) (by linarith) (by linarith)
  have hlip₁ := profile_sub_le hP.toIsProfile (show a ≤ a + 2 * e by linarith)
  set β₀ := P (a + W / 3) with hβ₀
  have hpe : 2 * e ≤ p := by linarith
  rcases le_or_gt p β₀ with h | hγpos
  · have heq : a + (1 - 7 * a) / 12 = a + 2 * e := by linarith
    rw [heq]
    constructor <;> linarith
  replace hγpos := sub_pos.mpr hγpos
  -- The upper tail `Hi n = S n ∩ (⌊(a + 2W/3) n⌋, ⌊(a + W) n⌋]`, with top `y n`.
  obtain ⟨y, b, -, hbW, -, hylim, -, hymem⟩ :=
    exists_prefixTop hP (s := a + W) (by linarith) (by linarith)
  obtain ⟨Hi, hHi⟩ : ∃ Hi : ℕ → Finset ℕ, ∀ n, Hi n =
      (Finset.Ioc ⌊(a + 2 * W / 3) * n⌋₊ ⌊(a + W) * n⌋₊).filter (· ∈ S n) := ⟨_, fun _ => rfl⟩
  have hHiS (n : ℕ) {z : ℕ} (hz : z ∈ Hi n) :
      ⌊(a + 2 * W / 3) * n⌋₊ < z ∧ z ≤ ⌊(a + W) * n⌋₊ ∧ z ∈ S n := by
    rw [hHi n, Finset.mem_filter, Finset.mem_Ioc] at hz
    exact ⟨hz.1.1, hz.1.2, hz.2⟩
  have hHicard : Tendsto (fun n => ((Hi n).card : ℝ) / n) U (𝓝 (p - β₀)) := by
    rw [← hcut, hpdef]
    refine ((hP.tendsto (a + W)).sub (hP.tendsto (a + 2 * W / 3))).congr fun n => ?_
    have hle : ⌊(a + 2 * W / 3) * n⌋₊ ≤ ⌊(a + W) * n⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
    have h := congrArg (fun k : ℕ => (k : ℝ)) (semigroupPrefixCard_eq_add (S n) hle)
    push_cast at h
    change (semigroupPrefixCard (S n) ⌊(a + W) * n⌋₊ : ℝ) / n -
      (semigroupPrefixCard (S n) ⌊(a + 2 * W / 3) * n⌋₊ : ℝ) / n = _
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
  have hμW2 : a + 2 * W / 3 ≤ μ₀ := by
    refine le_of_tendsto_of_tendsto (hfloor _ (by linarith)) hμlim ?_
    filter_upwards [hμmem, hl (eventually_gt_atTop 0)] with n hn hpos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
    have : (⌊(a + 2 * W / 3) * n⌋₊ : ℝ) ≤ μ n := by exact_mod_cast (hHiS n hn.1).1.le
    exact div_le_div_of_nonneg_right this hn'.le
  have hμe : a + W - 2 * e ≤ μ₀ := by
    by_contra! h
    exact hright μ μ₀ hμS hμlim (by linarith) h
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
  -- At the least upper point the pure triple sees only the lower tail.
  set Y := a + μ₀ with hY
  set t := (1 + Y) / 3 with ht
  have hyY : IsActualPeriod U S (fun n => leastPositive (S n) + μ n) Y := by
    refine ⟨?_, (hP.scale.add hμlim).congr fun n => by push_cast; ring, by linarith⟩
    filter_upwards [(leastPositive_actualPeriod hP ha).mem, hμS] with n hx hμ
    exact (S n).add_mem hx hμ
  have htri := pureTriple U S P a _ Y t hP h420 hyY (by linarith) (by linarith) (by linarith)
  have hβ : P (t - Y) = β₀ :=
    hP.toIsProfile.eq_of_const (by linarith) hflat₁
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  rw [windowMass, hβ] at htri
  have hr' := reflectedShell_minimum hP ha 1 (t := t) (s := s) (by linarith) (by linarith)
  push_cast at hr'
  have hβmin : W / 8 ≤ β₀ := by
    rcases le_max_iff.mp hr' with h | h <;> linarith
  have hβpos : 0 < β₀ := by linarith
  -- If the two masses tie, a small positive lower point gives a tighter reflection.
  have hden : p - β₀ < β₀ := by
    by_contra! h
    have hq : P (a + W / 4) = β₀ :=
      hP.toIsProfile.eq_of_const (by linarith) hflat₁
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    have hsite := profile_sub_le hP.toIsProfile (show a + W / 7 ≤ a + W / 4 by linarith)
    obtain ⟨z, ζ, haz, hz, hzP, hzlim, -, hmem⟩ :=
      exists_prefixTop hP (s := a + W / 7) (by linarith) (by linarith)
    have hzS : ∀ᶠ n in U, z n ∈ S n := hmem.mono fun n hn => (mem_prefixMembers.mp hn.2.1).2
    have hgap := (shellGap U S P a _ _ t s hP (hfloor _ (by linarith))
      (hfloor _ (by linarith)) (by linarith)).2 z ζ hzS hzlim
    have := profile_sub_le hP.toIsProfile haz
    exact hgap ⟨by linarith, by linarith⟩
  have hγe : b - μ₀ ≤ 2 * e := by linarith only [hbW, hμe]
  have hone : 7 * a + 3 * W = 1 := by linarith only [hW]
  -- The lower tail is denser. Translate its triple interval by the upper tail.
  exfalso
  obtain ⟨y', b', d, j, ρ, -, hb'W, hPb', hd, hj, hlo', hhi', hb'lim, hy'S, -, -, hblock'⟩ :=
    prefixLevBlock hP (t := a + W / 3) (by linarith) hβpos
  have hb'e : b' ≤ a + 2 * e := by
    by_contra! h
    exact hleft y' b' hy'S hb'lim h (by linarith)
  have hdj : d * j < 2 := by
    by_contra! h
    have h' : (2 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    linarith only [hlo', hb'e, hpe, hden, hβ₀, mul_le_mul_of_nonneg_right h' hβpos.le]
  obtain rfl : d = 1 := by have := Nat.le_mul_of_pos_right d hj; omega
  obtain rfl : j = 1 := by have := Nat.le_mul_of_pos_left j hd; omega
  push_cast at hlo' hhi'
  obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock' 3 (by norm_num)
  push_cast at hA hZ
  -- If the upper endpoint is tight, move the last summand into the full lower tail.
  obtain ⟨x, c, hx, hc, hc₁, hc₂⟩ : ∃ (x : ℕ → ℕ) (c : ℝ), (∀ᶠ n in U, x n ∈ S n) ∧
      Tendsto (fun n => (x n : ℝ) / n) U (𝓝 c) ∧ c ≤ a + (p - β₀) / 2 ∧
      1 < c + 3 * a + (b' - a) + 2 * β₀ + 3 * b := by
    by_cases h : 1 < a + 3 * a + (b' - a) + 2 * β₀ + 3 * b
    · exact ⟨_, a, (leastPositive_actualPeriod hP ha).mem, hP.scale, by linarith, h⟩
    replace h := le_of_not_gt h
    have hsite := profile_sub_le hP.toIsProfile (show a + (p - β₀) / 2 ≤ b' by linarith)
    obtain ⟨x, c, hac, hc, hcP, hclim, -, hmem⟩ :=
      exists_prefixTop hP (s := a + (p - β₀) / 2) (by linarith) (by linarith)
    have := profile_sub_le hP.toIsProfile hac
    exact ⟨x, c, hmem.mono fun n hn => (mem_prefixMembers.mp hn.2.1).2,
      hclim, hc, by linarith⟩
  refine final_terminal_translate hP hx hc hA hZ
    (hfill.mono fun n hn z => hn z (Subsingleton.elim _ _)) hHiC hHicard hμlim hylim
    ?_ ?_ ?_ ?_
  · linarith only [hlo', ha]
  · linarith only [hγe, hb'e, hden, hpe, hγpos, hβ₀]
  · linarith only [hγb, hbW, hb'e, hγpos, hpe, hone, hβ₀, hc₁]
  · linarith only [hc₂, hβ₀]

end Erdos361.Reciprocal
