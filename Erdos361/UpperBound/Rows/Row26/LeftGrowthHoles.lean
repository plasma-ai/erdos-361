module

public import Erdos361.UpperBound.Rows.Row26.LeftGrowthDonor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The reflected holes in the lower part of the surviving growth bracket

At scales up to `119/2000`, the left excess and the bracket bound the reflected holes on the
whole cutoff interval. Their disjoint lengths suffice to count the physical prefix directly.
-/

@[expose] public section

open Filter

namespace Erdos361.Row26

open Shared Certificates.LevBranches

private def lowerEndBound (h : ℕ) : ℚ :=
  if h = 2 then 661 / 5500 else if h = 3 then 3953 / 22000 else (2631 / 44000) * h

private def upperEndBound (h : ℕ) : ℚ :=
  if h = 2 then 177 / 1430 else (463 / 7480) * h

private structure Hole where
  lo : ℕ
  hi : ℕ
  arity : ℕ
  repeats : ℕ

private def Hole.left (H : Hole) : ℚ := (H.lo : ℚ) / 100000

private def Hole.right (H : Hole) : ℚ := (H.hi : ℚ) / 100000

private def Hole.length (H : Hole) : ℚ := H.right - H.left

private def Hole.ready (H : Hole) : Prop :=
  2 ≤ H.arity ∧ H.left ≤ H.right ∧ (H.repeats : ℚ) * H.right ≤ 1 ∧
    lowerEndBound H.arity < 1 - H.repeats * H.right ∧
    1 - H.repeats * H.left < upperEndBound H.arity

private instance (H : Hole) : Decidable H.ready := by unfold Hole.ready; infer_instance

private def holes : List Hole := [
  ⟨6259, 6284, 2, 14⟩,
  ⟨6284, 6310, 3, 13⟩,
  ⟨6310, 6340, 4, 12⟩,
  ⟨6340, 6372, 5, 11⟩,
  ⟨6372, 6412, 6, 10⟩,
  ⟨6412, 6460, 7, 9⟩,
  ⟨6460, 6520, 8, 8⟩,
  ⟨6520, 6597, 9, 7⟩,
  ⟨6597, 6700, 10, 6⟩,
  ⟨6700, 6844, 11, 5⟩,
  ⟨6844, 7061, 12, 4⟩,
  ⟨7061, 7421, 13, 3⟩,
  ⟨7421, 8143, 14, 2⟩,
  ⟨8143, 10306, 15, 1⟩,
  ⟨10306, 11132, 13, 2⟩,
  ⟨11132, 11408, 11, 3⟩,
  ⟨11408, 11546, 9, 4⟩,
  ⟨11546, 11628, 7, 5⟩,
  ⟨11628, 11683, 5, 6⟩,
  ⟨11683, 11718, 3, 7⟩,
  ⟨12518, 12568, 2, 7⟩,
  ⟨12568, 12680, 4, 6⟩,
  ⟨12680, 12824, 6, 5⟩,
  ⟨12824, 13040, 8, 4⟩,
  ⟨13040, 13401, 10, 3⟩,
  ⟨13401, 14122, 12, 2⟩,
  ⟨14122, 16286, 14, 1⟩,
  ⟨16286, 17112, 11, 2⟩,
  ⟨17112, 17387, 8, 3⟩,
  ⟨17387, 17525, 5, 4⟩,
  ⟨17525, 17596, 2, 5⟩,
  ⟨18811, 19020, 4, 4⟩,
  ⟨19020, 19381, 7, 3⟩,
  ⟨19381, 20102, 10, 2⟩,
  ⟨20102, 22265, 13, 1⟩,
  ⟨22265, 23092, 9, 2⟩,
  ⟨23092, 23367, 5, 3⟩,
  ⟨25081, 25360, 4, 3⟩,
  ⟨25360, 26081, 8, 2⟩,
  ⟨26081, 28245, 12, 1⟩,
  ⟨28336, 29071, 7, 2⟩,
  ⟨29208, 29327, 2, 3⟩]

private def chain (l : ℚ) : List Hole → Bool
  | [] => decide (l ≤ 7 / 23)
  | H :: rest => decide (l ≤ H.left ∧ H.ready) && chain H.right rest

private theorem holes_chain : chain (42 / 715) holes = true := by decide +kernel

private theorem holes_score : (7 / 23 - 42 / 715 - (holes.map Hole.length).sum : ℚ) ≤ 3 / 55 := by
  decide +kernel

private theorem endpoints {s a b p : ℝ} (hs₀ : 133 / 440 ≤ s) (ha : a ≤ 119 / 2000)
    (hlo : a + p ≤ b) (hU : levU 1 1 16 b a p ≤ 1) (hL : 1 ≤ levL 1 1 17 b a p)
    (hex : bound s < 7 * a / 8 + p) :
    42 / 715 ≤ a ∧ ∀ h : ℕ, 2 ≤ h →
      levL 1 1 h b a p ≤ (lowerEndBound h : ℝ) ∧ (upperEndBound h : ℝ) ≤ levU 1 1 h b a p := by
  unfold bound at hex
  norm_num [levL, levU] at hU hL
  have ha₀ : (42 / 715 : ℝ) ≤ a := by linarith only [hs₀, hex, hU, hL]
  have hL2 : 2 * b - 2 * p ≤ (661 / 5500 : ℝ) := by linarith only [hs₀, ha, hex, hU]
  have hL3 : a + 2 * b - 2 * p ≤ (3953 / 22000 : ℝ) := by linarith only [hs₀, ha, hex, hU]
  have hL4 : 2 * a + 2 * b - 2 * p ≤ (2631 / 11000 : ℝ) := by linarith only [hs₀, ha, hex, hU]
  have hU2 : (177 / 1430 : ℝ) ≤ 2 * a + 2 * p := by linarith only [hs₀, hex, ha₀]
  have hU3 : (1389 / 7480 : ℝ) ≤ 2 * a + b + 2 * p := by linarith only [hs₀, hlo, hex, hL]
  have hd : 0 ≤ b - a - p := by linarith only [hlo]
  refine ⟨ha₀, fun h hh => ?_⟩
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

private theorem charge {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) : ∀ {l : ℚ} {cs : List Hole}, chain l cs = true →
    (∀ H ∈ cs, H.ready → P H.right = P H.left) →
    P (7 / 23) ≤ P l + (7 / 23 - l) - ((cs.map Hole.length).sum : ℝ) := by
  intro l cs
  induction cs generalizing l with
  | nil =>
    intro hc _
    have hl : l ≤ 7 / 23 := of_decide_eq_true hc
    have hl' : (l : ℝ) ≤ ((7 / 23 : ℚ) : ℝ) := Rat.cast_le.mpr hl
    have h := profile_sub_le hP.toIsProfile hl'
    norm_num at *
    linarith
  | cons H cs ih =>
    intro hc heq
    obtain ⟨hH, htail⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hlo, hready⟩ : l ≤ H.left ∧ H.ready := of_decide_eq_true hH
    have h1 := profile_sub_le hP.toIsProfile (by exact_mod_cast hlo : (l : ℝ) ≤ H.left)
    have h2 := heq H List.mem_cons_self hready
    have h3 := ih htail (fun H' hH' => heq H' (List.mem_cons_of_mem _ hH'))
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, Hole.length, Rat.cast_sub]
    linarith only [h1, h2, h3]

/-- The reflected holes pay for the lower part of the retained donor bracket. -/
theorem left_growth_lower_holes {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s b p : ℝ} (hP : StandingProfile U S P a) (hfill : LeftUnitFills U S a b p)
    (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 7 / 23) (ha : a ≤ 119 / 2000) (hlo : a + p ≤ b)
    (hU : levU 1 1 16 b a p ≤ 1) (hL : 1 ≤ levL 1 1 17 b a p) (hex : bound s < 7 * a / 8 + p) :
    P s ≤ bound s := by
  obtain ⟨ha₀, hends⟩ := endpoints hs₀ ha hlo hU hL hex
  have hp := charge hP holes_chain (fun H _ hready => by
    obtain ⟨hh, huv, hgv, hL, hU⟩ := hready
    obtain ⟨hl, hu⟩ := hends H.arity hh
    exact leftUnit_profile_eq hP hfill (by exact_mod_cast huv) (by unfold Hole.right; positivity) hh
      (by exact_mod_cast hgv) (hl.trans_lt (by exact_mod_cast hL)) (lt_of_lt_of_le (by exact_mod_cast hU) hu))
  have hz := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale (42 / 715) ha₀
  have hnum : ((7 / 23 - 42 / 715 - (holes.map Hole.length).sum : ℚ) : ℝ) ≤
      ((3 / 55 : ℚ) : ℝ) := Rat.cast_le.mpr holes_score
  have hm := profile_monotone hP.toIsProfile hs₁
  norm_num at hnum hp
  unfold bound
  linarith only [hp, hz, hnum, hm, hs₀]

/-- Below `119/2000` the retained bracket is closed by physical prefix holes. -/
theorem unit_growth_of_upper {s : ℝ} (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 7 / 23)
    (hupper : LeftGrowthUnitDonor s (119 / 2000)) : LeftGrowthUnitDonor s 0 := by
  intro U S P a b hP hD ha htop hlarge hex hpair hgrow hscore hlo hhi hb hU hL hfill
  rcases le_or_gt a (119 / 2000) with hsmall | habove
  · exact left_growth_lower_holes hP hfill hs₀ hs₁ hsmall hlo hU hL hscore
  · exact hupper U S P a b hP hD habove htop hlarge hex hpair hgrow hscore hlo hhi hb hU hL hfill

end Erdos361.Row26
