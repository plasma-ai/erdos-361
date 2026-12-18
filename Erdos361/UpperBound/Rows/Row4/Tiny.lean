module

public import Erdos361.UpperBound.Rows.Row4.CapAssembly
import Erdos361.UpperBound.Rows.Row4.LevPrefix
import Erdos361.UpperBound.Rows.T7.AdjacentPeriods
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 4 at minimum scales up to 1/285

On multiples of `4620`, the truncated cap at height `21/50` pairs four windows of
two adjacent actual periods. Their mean is in `[1981/25650, 1013/12825]`. The
Lev bound for the residual prefix is convex in that mean, so the two endpoints
give the bound `1/12`.
-/

@[expose] public section

namespace Erdos361.Row4

open Shared

private theorem floor_lev_at {t C : ℝ} {k : ℕ} (ht : 0 < t) (hC : 0 ≤ C)
    (hlo : (k : ℝ) * t ≤ C) (hhi : C < ((k : ℝ) + 1) * t) :
    ⌊C / t⌋₊ = k :=
  (Nat.floor_eq_iff (div_nonneg hC ht.le)).mpr
    ⟨(le_div_iff₀ ht).mpr hlo, (div_lt_iff₀ ht).mpr hhi⟩

/-- The lower mean of the adjacent periods. -/
private theorem tinyLev_lower : 1981 / 25650 +
    T7.levPrefix (7 / 20) (7 / 20) (2 / 15) (3817 / 51300) ≤ 1 / 12 := by
  have h₁ : ⌊(1 : ℝ) / (3817 / 51300)⌋₊ = 13 :=
    floor_lev_at (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₈ : ⌊(7 / 20 : ℝ) / (3817 / 51300)⌋₊ = 4 :=
    floor_lev_at (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₁₃ : ⌊(2 / 15 : ℝ) / (3817 / 51300)⌋₊ = 1 :=
    floor_lev_at (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold T7.levPrefix T7.levBound
  rw [h₁, h₈, h₁₃]
  norm_num [max_def]

/-- The upper mean of the adjacent periods. -/
private theorem tinyLev_upper : 1013 / 12825 +
    T7.levPrefix (7 / 20) (7 / 20) (2 / 15) (3457 / 51300) ≤ 1 / 12 := by
  have h₁ : ⌊(1 : ℝ) / (3457 / 51300)⌋₊ = 14 :=
    floor_lev_at (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₈ : ⌊(7 / 20 : ℝ) / (3457 / 51300)⌋₊ = 5 :=
    floor_lev_at (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₁₃ : ⌊(2 / 15 : ℝ) / (3457 / 51300)⌋₊ = 1 :=
    floor_lev_at (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold T7.levPrefix T7.levBound
  rw [h₁, h₈, h₁₃]
  norm_num [max_def]

/-- The endpoints bound every intermediate mean. -/
private theorem tinyLev_le {m : ℝ} (hlo : 1981 / 25650 ≤ m) (hhi : m ≤ 1013 / 12825) :
    m + T7.levPrefix (7 / 20) (7 / 20) (2 / 15) (23 / 60 - 4 * m) ≤ 1 / 12 := by
  let θ : ℝ := 570 * (1013 / 12825 - m)
  have hθ : 0 ≤ θ := by dsimp only [θ]; linarith only [hhi]
  have hθ' : 0 ≤ 1 - θ := by dsimp only [θ]; linarith only [hlo]
  have hm : m = θ * (1981 / 25650) + (1 - θ) * (1013 / 12825) := by
    dsimp only [θ]
    ring
  have ht : 23 / 60 - 4 * m = θ * (3817 / 51300) + (1 - θ) * (3457 / 51300) := by
    dsimp only [θ]
    ring
  let F := T7.levPrefix (7 / 20) (7 / 20) (2 / 15)
  have hmix := (T7.convexOn_levPrefix (by norm_num : (0 : ℝ) ≤ 7 / 20)
    (by norm_num : (0 : ℝ) ≤ 7 / 20) (by norm_num : (0 : ℝ) ≤ 2 / 15)).2
    (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 3817 / 51300))
    (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 3457 / 51300)) hθ hθ' (by ring)
  simp only [smul_eq_mul] at hmix
  rw [← ht] at hmix
  change m + F (23 / 60 - 4 * m) ≤ 1 / 12
  calc m + F (23 / 60 - 4 * m) ≤
      θ * (1981 / 25650 + F (3817 / 51300)) + (1 - θ) * (1013 / 12825 + F (3457 / 51300)) := by
        dsimp only [F]
        nlinarith only [hm, hmix]
    _ ≤ θ * (1 / 12) + (1 - θ) * (1 / 12) :=
      add_le_add (mul_le_mul_of_nonneg_left tinyLev_lower hθ)
        (mul_le_mul_of_nonneg_left tinyLev_upper hθ')
    _ = 1 / 12 := by ring

/-- The tiny range follows from the rank bound at height `21/50` and minimum scale zero. -/
theorem tiny_of_rankCap (hrank : RankCapAt (21 / 50) 0) :
    ScaledPrefixBound 4620 (23 / 60) (1 / 12) 0 (1 / 285) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hc ha _ hsmall hH => ?_
  have h4620 := hc.mono fun _ hn => hn.1
  have hx := hc.mono fun _ hn => hn.2
  obtain ⟨m, hm₀, hm₁, hmass⟩ :=
    T7.profile_le_of_adjacentPeriods hP hx (r := 1981 / 25650) (c := 21 / 50)
      (s := 23 / 60) ha hsmall (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun y Y u v hy hu hv hb ht =>
        truncatedPair_of_rankCapAt hrank (by norm_num) hP h4620 hH ha hy hu hv hb ht)
  have hm₁' : m ≤ 1013 / 12825 := by linarith only [hm₁]
  have hpos : 0 < 23 / 60 - 4 * m := by linarith only [hm₁']
  exact hH.not_ge (hmass.trans ((add_le_add_right (levPrefix_le hP h4620 hH hpos) m).trans
    (tinyLev_le hm₀ hm₁')))

end Erdos361.Row4
