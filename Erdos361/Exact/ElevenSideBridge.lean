module

public import Erdos361.Exact.ElevenSideData
import all Erdos361.UpperBound.Rows.Row21.BridgeHoles
import Erdos361.Certificates.LevBranches.Sound
import Erdos361.Certificates.Row26Left.GrowthDonorData
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strictness of the four-window bridge

A slightly lower intercept allows the Lev certificate to test equality
as well as excess. The only surviving bracket forces the same reflected
holes and hence the bound at seven twenty-thirds.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row21 Shared Certificates Certificates.LevBranches

private def bridgeBox : Box where
  s0 := NQ.ofFrac 3 10
  s1 := NQ.ofFrac 7 23
  a0 := NQ.ofFrac 4 75
  a1 := NQ.ofFrac 7 115
  clip := [row (nat 6) (nat 0) (neg 15) (nat 0) (nat 1),
    row (neg 1) (nat 0) (nat 5) (nat 0) (nat 0)]
  rate := SQ.ofNQ (NQ.ofFrac 7 8)
  slope := SQ.ofNQ (NQ.ofFrac 4 11)
  intercept := SQ.negate (SQ.ofNQ (NQ.ofFrac 600001 11000000))
  top0 := nat 0
  topS := nat 1
  topA := neg 4
  divisor := 420
  hmax := 18
  stepped := true
  dropEight := false

private theorem bridge_extra : bridgeBox.extraOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem bridge_steps : ∀ d ∈ List.range' 1 15,
    (List.range' 1 (15 / d)).all (Row26Left.unitGrowthFamily bridgeBox d) = true := by
  intro d hd
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

private theorem bridge_endpoints {s a b p : ℝ} (hs₀ : 3 / 10 ≤ s) (hb : b ≤ s - 4 * a)
    (hlo : a + p ≤ b) (hU : levU 1 1 16 b a p ≤ 1) (hL : 1 ≤ levL 1 1 17 b a p)
    (hex : bound s ≤ 7 * a / 8 + p) :
    42 / 715 ≤ a ∧ ∀ h : ℕ, 2 ≤ h →
      levL 1 1 h b a p ≤ (lowerEndBound h : ℝ) ∧ (upperEndBound h : ℝ) ≤ levU 1 1 h b a p := by
  unfold bound at hex
  norm_num [levL, levU] at hU hL
  have ha : (42 / 715 : ℝ) ≤ a := by linarith only [hs₀, hex, hU, hL]
  have hL2 : 2 * b - 2 * p ≤ (1471 / 12265 : ℝ) := by linarith only [hs₀, hb, hex, hU]
  have hL3 : a + 2 * b - 2 * p ≤ (2199 / 12265 : ℝ) := by linarith only [hs₀, hb, hex, hU]
  have hL4 : 2 * a + 2 * b - 2 * p ≤ (166 / 695 : ℝ) := by linarith only [hlo, hb, hex, hU]
  have hU2 : (177 / 1430 : ℝ) ≤ 2 * a + 2 * p := by linarith only [hs₀, hex, hU, hL]
  have hU3 : (1389 / 7480 : ℝ) ≤ 2 * a + b + 2 * p := by linarith only [hs₀, hlo, hex, hL]
  have hd : 0 ≤ b - a - p := by linarith only [hlo]
  refine ⟨ha, fun h hh => ?_⟩
  have hlower : levL 1 1 h b a p ≤ (lowerEndBound h : ℝ) := by
    rcases (show h = 2 ∨ h = 3 ∨ 4 ≤ h by omega) with rfl | rfl | h₄
    · norm_num [lowerEndBound, levL]
      linarith only [hL2]
    · norm_num [lowerEndBound, levL]
      linarith only [hL3]
    · have h₄R : (4 : ℝ) ≤ h := by exact_mod_cast h₄
      have h₀ : (0 : ℝ) ≤ h := Nat.cast_nonneg _
      have hcmp := mul_le_mul_of_nonneg_left hL4 h₀
      have herr := mul_nonneg (sub_nonneg.mpr h₄R) hd
      norm_num [lowerEndBound, show h ≠ 2 by omega, show h ≠ 3 by omega, levL]
      nlinarith only [hcmp, herr]
  have hupper : (upperEndBound h : ℝ) ≤ levU 1 1 h b a p := by
    rcases (show h = 2 ∨ 3 ≤ h by omega) with rfl | h₃
    · norm_num [upperEndBound, levU]
      linarith only [hU2]
    · have h₃R : (3 : ℝ) ≤ h := by exact_mod_cast h₃
      have h₀ : (0 : ℝ) ≤ h := Nat.cast_nonneg _
      have hcmp := mul_le_mul_of_nonneg_left hU3 h₀
      have herr := mul_nonneg (sub_nonneg.mpr h₃R) hd
      norm_num [upperEndBound, show h ≠ 2 by omega, levU]
      nlinarith only [hcmp, herr]
  exact ⟨hlower, hupper⟩

private theorem bridge_bound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s b p : ℝ}
    (hP : StandingProfile U S P a) (hfill : Row26.LeftUnitFills U S a b p)
    (hs₀ : 3 / 10 ≤ s) (hb : b ≤ s - 4 * a) (hlo : a + p ≤ b)
    (hU : levU 1 1 16 b a p ≤ 1) (hL : 1 ≤ levL 1 1 17 b a p) (hex : bound s ≤ 7 * a / 8 + p) :
    P (7 / 23) ≤ 3 / 55 := by
  obtain ⟨ha, hends⟩ := bridge_endpoints hs₀ hb hlo hU hL hex
  have hp := charge hP holes_chain (fun H _ hready => by
    obtain ⟨hh, huv, hgv, hL, hU⟩ := hready
    obtain ⟨hl, hu⟩ := hends H.arity hh
    exact Row26.leftUnit_profile_eq hP hfill (by exact_mod_cast huv)
      (by unfold Hole.right; positivity) hh (by exact_mod_cast hgv)
      (hl.trans_lt (by exact_mod_cast hL)) (lt_of_lt_of_le (by exact_mod_cast hU) hu))
  have hz := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale (42 / 715) ha
  have hz' : P ((42 / 715 : ℚ) : ℝ) = 0 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hz
  have hnum' : (7 / 23 : ℝ) - ((42 / 715 : ℚ) : ℝ) -
      ((holes.map Hole.length).sum : ℝ) ≤ 3 / 55 := by
    have h : ((7 / 23 - 42 / 715 - (holes.map Hole.length).sum : ℚ) : ℝ) ≤
        ((3 / 55 : ℚ) : ℝ) := Rat.cast_le.mpr holes_score
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] using h
  linarith only [hp, hz', hnum']

theorem eleven_side_left_bridge {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : ElevenSideData U S P a s) (hs₁ : s ≤ 7 / 23)
    (ha₀ : (6 * s - 1) / 15 ≤ a) (ha₁ : a ≤ s / 5) :
    7 * a / 8 + P (s - 4 * a) < bound s := by
  have hP := D.hP
  have hD := D.hD
  have hs₀ := D.hl.le
  by_contra! hscore
  let t := s - 4 * a
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hp : 0 < P t := by
    unfold bound at hscore
    change _ ≤ 7 * a / 8 + P t at hscore
    linarith only [hscore, hs₀, ha₁]
  obtain ⟨b, d, k, ρ, hd, hk, hb, hlo, hhi, hfill⟩ := Row26.growth_donor_fill hP ht hp
  have hlev (h : ℕ) (hh : 2 * k ≤ h) (hdD : d ∣ bridgeBox.divisor) (hdh : d ∣ h) :
      1 ≤ levL d k h b a (P t) ∨ levU d k h b a (P t) ≤ 1 := by
    by_contra! h
    have hbad := hfill _ hh 1 1 h.1 h.2
    obtain ⟨n, hfill, hnD, hn⟩ := (hbad.and (hD.and hP.omits)).exists
    apply hn (hfill n ?_ (by simp) (by simp))
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (hdD.trans hnD),
      (ZMod.natCast_eq_zero_iff _ _).mpr hdh, zero_mul]
  have htop : bridgeBox.top s a = t := by
    norm_num [bridgeBox, Box.top, val_nat, val_neg, t]
    ring
  have hbase : ∀ r ∈ bridgeBox.base, r.Holds ![s, b, a, P t] := by
    intro r hr
    have ha₀' : (4 / 75 : ℝ) ≤ a := by linarith
    have ha₁' : a ≤ (7 / 115 : ℝ) := by linarith
    have hscore' : (4 * s - 3 / 5) / 11 ≤ 7 * a / 8 + P t := hscore
    simp only [bridgeBox, Box.base, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [row_holds, val_nat, val_neg, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] <;>
      first | exact ⟨by linarith, by linarith⟩ | linarith
  obtain ⟨rfl, rfl, hU, hL⟩ := Row26.unit_bracket_of_checked_box bridgeBox (fun _ => rfl)
    bridge_extra bridge_steps (by linarith) (by norm_num [bridgeBox]; linarith) hp.le hd hk
    (by simpa only [htop] using hb) hlo hhi hlev hbase
  have hfill' : Row26.LeftUnitFills U S a b (P t) := by
    intro h hh α β hα hβ
    filter_upwards [hfill h (by omega) α β hα hβ] with n hn z hz₁ hz₂
    exact hn z (Subsingleton.elim _ _) hz₁ hz₂
  exact (D.hT hs₁).not_ge (bridge_bound hP hfill' hs₀ hb (by simpa using hlo) hU hL hscore)

end Erdos361.Reciprocal
