module

public import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Hits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Equality in the reversed windows at scale one twelfth -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}

/-- Two full intervals leave no mass in the reflection of their sum. -/
private theorem full_reflection {a l r u v : ℝ} (hP : StandingProfile U S P a)
    (hl : 0 ≤ l) (hlr : l < r) (huv : u < v)
    (h₁ : P r - P l = r - l) (h₂ : P v - P u = v - u) :
    P (1 - l - u) = P (1 - r - v) := by
  have h {x y : ℝ} (hxy : x ≤ y) := profile_sub_le hP.toIsProfile hxy
  have hconst := (exclusion U S P (1 - r - v) (1 - l - u) hP.toIsProfile hP.omits (by
    intro z ζ hlo hhi hz hζ
    have homit : ∀ᶠ n in U, ¬ MemInt (S n) ((n : ℤ) - (z n : ℤ)) :=
      (hP.omits.and hz).mono fun _ hn => not_memInt_sub hn.1 hn.2
    have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
      tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
    have hlim : Tendsto (fun n : ℕ => (((n : ℤ) - (z n : ℤ) : ℤ) : ℝ) / n) U
        (𝓝 (2 * ((1 - ζ) / 2))) := by
      rw [show 2 * ((1 - ζ) / 2) = 1 - ζ by ring]
      simpa only [Int.cast_sub, Int.cast_natCast, sub_div] using hone.sub hζ
    let x := max l (1 - ζ - v)
    let y := min r (1 - ζ - u)
    have hxy : x < y := max_lt (lt_min hlr (by linarith)) (lt_min (by linarith) (by linarith))
    have hlx : l ≤ x := le_max_left _ _
    have hyr : y ≤ r := min_le_left _ _
    have hx : 1 - ζ - v ≤ x := le_max_right _ _
    have hy : y ≤ 1 - ζ - u := min_le_right _ _
    have hp := pairCountOmittedLimit hP.toIsProfile homit hlim (hl.trans hlx) hxy.le
    exfalso
    linarith [h hlx, h hyr, h (show u ≤ 2 * ((1 - ζ) / 2) - y by linarith),
      h (show 2 * ((1 - ζ) / 2) - x ≤ v by linarith)])).2
  apply le_antisymm _ (profile_monotone hP.toIsProfile (by linarith))
  by_contra! hlt
  let ε := (P (1 - l - u) - P (1 - r - v)) / 3
  have hε : 0 < ε := by unfold ε; linarith
  have hδ : ε < (1 - l - u) - (1 - r - v) := by
    unfold ε
    linarith [h (show 1 - r - v ≤ 1 - l - u by linarith)]
  have heq := hconst (1 - l - u - ε) (1 - r - v + ε) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hleft := h (show 1 - r - v ≤ 1 - r - v + ε by linarith)
  have hright := h (show 1 - l - u - ε ≤ 1 - l - u by linarith)
  unfold ε at heq hleft hright
  linarith

/-- At scale one twelfth both strings of reversed windows must attain
equality. In units of 1/48 this fills (21,22], (17,18] and (13,14]. -/
theorem seven_mid_equality (hP : StandingProfile U S P (1 / 12))
    (hm : 1 / 8 ≤ P (11 / 24)) (hc : WindowPairCap P (1 / 12)) : False := by
  have hz := profileZeroBelowScale U S P (1 / 12) hP.toIsProfile hP.scale
  have hz₁ := hz (1 / 48) (by norm_num)
  have hz₂ := hz (2 / 48) (by norm_num)
  have hz₄ := hz (4 / 48) (by norm_num)
  have hp₁ := hc (21 / 48) (5 / 48) (by norm_num) (by norm_num) (by norm_num)
  have hp₂ := hc (17 / 48) (9 / 48) (by norm_num) (by norm_num) (by norm_num)
  have hp₃ := hc (13 / 48) (13 / 48) (by norm_num) (by norm_num) (by norm_num)
  have hq₁ := hc (22 / 48) (2 / 48) (by norm_num) (by norm_num) (by norm_num)
  have hq₂ := hc (18 / 48) (6 / 48) (by norm_num) (by norm_num) (by norm_num)
  have hq₃ := hc (14 / 48) (10 / 48) (by norm_num) (by norm_num) (by norm_num)
  have hq₄ := hc (18 / 48) (8 / 48) (by norm_num) (by norm_num) (by norm_num)
  have htop := profile_sub_le hP.toIsProfile (show 21 / 48 ≤ 22 / 48 by norm_num)
  have hmid := profile_sub_le hP.toIsProfile (show 17 / 48 ≤ 18 / 48 by norm_num)
  have hlow := profile_sub_le hP.toIsProfile (show 13 / 48 ≤ 14 / 48 by norm_num)
  have h₅ := profile_monotone hP.toIsProfile (show 5 / 48 ≤ 6 / 48 by norm_num)
  have h₉ := profile_monotone hP.toIsProfile (show 9 / 48 ≤ 10 / 48 by norm_num)
  have hz' := hz (2 / 48 - 1 / 12) (by norm_num)
  norm_num [windowMass] at hz₁ hz₂ hz₄ hz' hp₁ hp₂ hp₃ hq₁ hq₂ hq₃ hq₄ htop hmid hlow h₅ h₉
  have h₁ : P (11 / 24) - P (7 / 16) = 11 / 24 - 7 / 16 := by linarith
  have h₆ := full_reflection hP (by norm_num) (by norm_num) (by norm_num) h₁ h₁
  norm_num at h₆
  have h₂ : P (3 / 8) - P (17 / 48) = 3 / 8 - 17 / 48 := by linarith
  have h₁₀ := full_reflection hP (by norm_num) (by norm_num) (by norm_num) h₁ h₂
  norm_num at h₁₀
  have h₃ : P (7 / 24) - P (13 / 48) = 7 / 24 - 13 / 48 := by linarith
  have h₂₂ := full_reflection hP (by norm_num) (by norm_num) (by norm_num) h₃ h₃
  norm_num at h₂₂
  linarith [profile_monotone hP.toIsProfile (show 5 / 12 ≤ 7 / 16 by norm_num)]

end Erdos361.Reciprocal
