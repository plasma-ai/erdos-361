module

public import Erdos361.UpperBound.Rows.Row21.Basic
public import Erdos361.UpperBound.Rows.Row26.LeftGrowthDonor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The reflected holes for the step-one bridge donor

The only surviving Lev bracket has `U₁₆ ≤ 1 ≤ L₁₇`. With the excess inequality these give
uniform bounds on `L_h` and `U_h` across the whole bridge. The intervals below are disjoint
closed subintervals of their reflected holes, so their lengths subtract from the prefix.
-/

@[expose] public section

open Filter

namespace Erdos361.Row21

open Shared Certificates.LevBranches

private def lowerEndBound (h : ℕ) : ℚ :=
  if h = 2 then 1471 / 12265 else if h = 3 then 2199 / 12265 else (83 / 1390) * h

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
  ⟨6377, 6417, 6, 10⟩,
  ⟨6418, 6466, 7, 9⟩,
  ⟨6467, 6528, 8, 8⟩,
  ⟨6529, 6608, 9, 7⟩,
  ⟨6609, 6714, 10, 6⟩,
  ⟨6715, 6863, 11, 5⟩,
  ⟨6864, 7086, 12, 4⟩,
  ⟨7087, 7458, 13, 3⟩,
  ⟨7459, 8201, 14, 2⟩,
  ⟨8202, 10431, 15, 1⟩,
  ⟨10432, 11187, 13, 2⟩,
  ⟨11188, 11438, 11, 3⟩,
  ⟨11439, 11564, 9, 4⟩,
  ⟨11565, 11640, 7, 5⟩,
  ⟨11641, 11690, 5, 6⟩,
  ⟨11691, 11724, 3, 7⟩,
  ⟨12518, 12572, 2, 7⟩,
  ⟨12573, 12685, 4, 6⟩,
  ⟨12686, 12834, 6, 5⟩,
  ⟨12835, 13057, 8, 4⟩,
  ⟨13058, 13429, 10, 3⟩,
  ⟨13430, 14172, 12, 2⟩,
  ⟨14173, 16402, 14, 1⟩,
  ⟨16403, 17158, 11, 2⟩,
  ⟨17159, 17410, 8, 3⟩,
  ⟨17411, 17535, 5, 4⟩,
  ⟨17536, 17601, 2, 5⟩,
  ⟨18811, 19028, 4, 4⟩,
  ⟨19029, 19400, 7, 3⟩,
  ⟨19401, 20143, 10, 2⟩,
  ⟨20144, 22374, 13, 1⟩,
  ⟨22375, 23129, 9, 2⟩,
  ⟨23130, 23381, 5, 3⟩,
  ⟨25081, 25371, 4, 3⟩,
  ⟨25372, 26115, 8, 2⟩,
  ⟨26116, 28345, 12, 1⟩,
  ⟨28346, 29100, 7, 2⟩,
  ⟨29208, 29335, 2, 3⟩
]

private def chain (l : ℚ) : List Hole → Bool
  | [] => decide (l ≤ 7 / 23)
  | H :: rest => decide (l ≤ H.left ∧ H.ready) && chain H.right rest

private theorem holes_chain : chain (42 / 715) holes = true := by decide +kernel

private theorem holes_score : (7 / 23 - 42 / 715 - (holes.map Hole.length).sum : ℚ) ≤ 3 / 55 := by
  decide +kernel

private theorem endpoints {s a b p : ℝ} (hs₀ : 3 / 10 ≤ s) (hb : b ≤ s - 4 * a)
    (hlo : a + p ≤ b) (hU : levU 1 1 16 b a p ≤ 1) (hL : 1 ≤ levL 1 1 17 b a p)
    (hex : bound s < 7 * a / 8 + p) :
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

private theorem charge {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) : ∀ {l : ℚ} {cs : List Hole}, chain l cs = true →
    (∀ H ∈ cs, H.ready → P H.right = P H.left) →
    P (7 / 23) ≤ P l + (7 / 23 - l) - ((cs.map Hole.length).sum : ℝ) := by
  intro l cs
  induction cs generalizing l with
  | nil =>
    intro hc _
    have hl : l ≤ 7 / 23 := of_decide_eq_true hc
    have hl' : (l : ℝ) ≤ 7 / 23 := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hl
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

/-- The step-one bracket excludes enough of the prefix to contradict an excess at `s`. -/
theorem bridge_holes {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s b p : ℝ}
    (hP : StandingProfile U S P a) (hfill : Row26.LeftUnitFills U S a b p)
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 7 / 23) (hb : b ≤ s - 4 * a) (hlo : a + p ≤ b)
    (hU : levU 1 1 16 b a p ≤ 1) (hL : 1 ≤ levL 1 1 17 b a p) (hex : bound s < 7 * a / 8 + p) :
    P s ≤ bound s := by
  obtain ⟨ha, hends⟩ := endpoints hs₀ hb hlo hU hL hex
  have hp := charge hP holes_chain (fun H _ hready => by
    obtain ⟨hh, huv, hgv, hL, hU⟩ := hready
    obtain ⟨hl, hu⟩ := hends H.arity hh
    exact Row26.leftUnit_profile_eq hP hfill (by exact_mod_cast huv) (by unfold Hole.right; positivity) hh
      (by exact_mod_cast hgv) (hl.trans_lt (by exact_mod_cast hL)) (lt_of_lt_of_le (by exact_mod_cast hU) hu))
  have hz := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale (42 / 715) ha
  have hm := profile_monotone hP.toIsProfile hs₁
  have hz' : P ((42 / 715 : ℚ) : ℝ) = 0 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hz
  have hnum' : (7 / 23 : ℝ) - ((42 / 715 : ℚ) : ℝ) -
      ((holes.map Hole.length).sum : ℝ) ≤ 3 / 55 := by
    have h : ((7 / 23 - 42 / 715 - (holes.map Hole.length).sum : ℚ) : ℝ) ≤
        ((3 / 55 : ℚ) : ℝ) := Rat.cast_le.mpr holes_score
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] using h
  unfold bound
  linarith only [hp, hz', hnum', hm, hs₀]

end Erdos361.Row21
