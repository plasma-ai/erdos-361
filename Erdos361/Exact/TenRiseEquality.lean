module

public import Erdos361.Exact.TenRiseData
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row1.TwoWindows
import Erdos361.UpperBound.Rows.Row6.Short
import Erdos361.UpperBound.Rows.T3.Shell
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Equality in the four reflections on the rising order-ten interval -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem add_period {x y : ℕ → ℕ} {X Y : ℝ}
    (hx : IsActualPeriod U S x X) (hy : IsActualPeriod U S y Y) :
    IsActualPeriod U S (fun n => x n + y n) (X + Y) :=
  Row1.isActualPeriod_add hx.mem hy.mem hx.tendsto hy.tendsto (add_pos hx.pos hy.pos)

private theorem reflect (hP : StandingProfile U S P a) {y : ℕ → ℕ} {Y u v : ℝ}
    (hy : IsActualPeriod U S y Y) (hu : 0 ≤ u) (huv : u ≤ v) :
    P v - P u + (P (1 - Y - u) - P (1 - Y - v)) ≤ v - u := by
  obtain ⟨ho, ht⟩ := omittedPeriodMultiple hP hy 1
  have h := pairCountOmittedLimit hP.toIsProfile ho (c := (1 - Y) / 2) (by
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    simpa using ht) hu huv
  rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h

/-- A band of positive mass has an actual period near its lower end,
with the distance controlled by the missing mass. -/
private theorem lower_period (hP : StandingProfile U S P a) {u v ε : ℝ}
    (hu : 0 < u) (huv : u ≤ v) (hm : P u < P v) (hε : 0 < ε) :
    ∃ (y : ℕ → ℕ) (Y : ℝ), u ≤ Y ∧ Y ≤ v ∧ Y ≤ v - (P v - P u) + ε ∧
      IsActualPeriod U S y Y := by
  let t := min v (v - (P v - P u) + ε)
  have hut : u ≤ t := le_min huv (by linarith [Shared.profile_sub_le hP.toIsProfile huv])
  have hpt : P u < P t := by
    simp only [t, min_def]
    split
    · exact hm
    · rename_i h
      linarith [Shared.profile_sub_le hP.toIsProfile (le_of_not_ge h)]
  obtain ⟨y, Y, hy, hy', hm', ht⟩ := T3.exists_member_of_lt hP hu.le hut hpt
  exact ⟨y, Y, hy, (le_min_iff.mp hy').1, (le_min_iff.mp hy').2, hm', ht, hu.trans_le hy⟩

private theorem upper_period (hP : StandingProfile U S P a) {u v ε : ℝ}
    (hu : 0 < u) (huv : u ≤ v) (hm : P u < P v) (hε : 0 < ε) :
    ∃ (y : ℕ → ℕ) (Y : ℝ), u ≤ Y ∧ Y ≤ v ∧ u + (P v - P u) - ε ≤ Y ∧
      IsActualPeriod U S y Y := by
  let t := max u (u + (P v - P u) - ε)
  have htv : t ≤ v := max_le huv (by linarith [Shared.profile_sub_le hP.toIsProfile huv])
  have hpt : P t < P v := by
    simp only [t, max_def]
    split
    · rename_i h
      linarith [Shared.profile_sub_le hP.toIsProfile h]
    · exact hm
  have ht₀ : 0 < t := hu.trans_le (le_max_left _ _)
  obtain ⟨y, Y, hy, hy', hm', ht⟩ := T3.exists_member_of_lt hP ht₀.le htv hpt
  exact ⟨y, Y, (max_le_iff.mp hy).1, hy', (max_le_iff.mp hy).2, hm', ht, ht₀.trans_le hy⟩

/-- Reflect the lower halves of the second and third bands into each other. -/
private theorem lower_reflections (hP : StandingProfile U S P a)
    (ha : 997 / 11000 ≤ a) (ha' : a ≤ 1022 / 11000)
    (hm : P (1983 / 11000) < P (21 / 110)) (hn : P (2985 / 11000) < P (31 / 110)) :
    let M := P (21 / 110) - P (1983 / 11000) + (P (31 / 110) - P (2985 / 11000))
    2 * M ≤ a - 6 / 110 ∧ M ≤ 6 * a - 58 / 110 := by
  intro M
  have bound {y : ℕ → ℕ} {Y : ℝ} (hy : IsActualPeriod U S y Y)
      (hl : 54 / 100 ≤ Y) (hu : Y ≤ 6 / 10) : M ≤ Y - 58 / 110 := by
    have h := reflect hP hy (u := 1 - Y - 31 / 110) (v := 21 / 110)
      (by linarith) (by linarith)
    rw [show 1 - Y - (1 - Y - 31 / 110) = 31 / 110 by ring] at h
    dsimp [M]
    linarith only [h, Shared.profile_monotone hP.toIsProfile
      (show 1 - Y - 31 / 110 ≤ 1983 / 11000 by linarith),
      Shared.profile_monotone hP.toIsProfile
      (show 1 - Y - 21 / 110 ≤ 2985 / 11000 by linarith)]
  have hx := leastPositive_actualPeriod hP (show 0 < a by linarith)
  constructor
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨y, Y, hy, hy', hy'', hyP⟩ := lower_period hP (ε := ε / 2)
      (by norm_num) (by norm_num) hm (by linarith)
    obtain ⟨z, Z, hz, hz', hz'', hzP⟩ := lower_period hP (ε := ε / 2)
      (by norm_num) (by norm_num) hn (by linarith)
    have h := bound (add_period (add_period hx hyP) hzP) (by linarith) (by linarith)
    dsimp [M] at h ⊢
    linarith only [h, hy'', hz'']
  · have h6 := Row6.isActualPeriod_mul hx (m := 6) (by decide)
    norm_num at h6
    exact bound h6 (by linarith) (by linarith)

/-- Reflect the upper half of the second band into itself. -/
private theorem upper_reflections (hP : StandingProfile U S P a)
    {x : ℕ → ℕ} {b : ℝ} (hx : IsActualPeriod U S x b)
    (hb : b ≤ 1104 / 11000) (hm : P (21 / 110) < P (2207 / 11000)) :
    let M := P (2207 / 11000) - P (21 / 110)
    3 * M ≤ 1 - 4 * b - 63 / 110 ∧ 4 * M ≤ 1 - 2 * b - 84 / 110 := by
  intro M
  have bound {y : ℕ → ℕ} {Y : ℝ} (hy : IsActualPeriod U S y Y)
      (hu : Y ≤ 605 / 1000) : 2 * M ≤ 1 - Y - 42 / 110 := by
    have h := reflect hP hy (u := 21 / 110) (v := 1 - Y - 21 / 110)
      (by norm_num) (by linarith)
    rw [show 1 - Y - (1 - Y - 21 / 110) = 21 / 110 by ring] at h
    dsimp [M]
    linarith only [h, Shared.profile_monotone hP.toIsProfile
      (show 2207 / 11000 ≤ 1 - Y - 21 / 110 by linarith)]
  have both {ε : ℝ} (hε : 0 < ε) :
      3 * M ≤ 1 - 4 * b - 63 / 110 + ε ∧ 4 * M ≤ 1 - 2 * b - 84 / 110 + ε := by
    obtain ⟨y, Y, _, hy', hy'', hyP⟩ := upper_period hP (ε := ε / 2)
      (by norm_num) (by norm_num) hm (by linarith)
    have h₂ := add_period hx hx
    have h₃ := bound (add_period (add_period h₂ h₂) hyP) (by linarith)
    have h₄ := bound (add_period h₂ (add_period hyP hyP)) (by linarith)
    dsimp [M] at h₃ h₄ ⊢
    constructor <;> linarith only [h₃, h₄, hy'', hε]
  exact ⟨le_of_forall_pos_le_add fun _ hε => (both hε).1,
    le_of_forall_pos_le_add fun _ hε => (both hε).2⟩

/-- Both pairs of reflection bounds must be tight, forcing a full first band. -/
theorem ten_rise_equality (hP : StandingProfile U S P a)
    (hm : P (921 / 3080) = 3 / 56) (hc : TenRiseClusters U S P a) :
    P (1 / 10) - P (1 / 11) = 1 / 110 := by
  obtain ⟨b, y, hy, ha, ha', hb, hb', hg, hg'⟩ := hc
  have hsite := @Shared.profile_sub_le _ _ _ _ hP.toIsProfile
  have hzero := Shared.profileZeroBelowScale _ _ _ _ hP.toIsProfile hP.scale a le_rfl
  have hx := hsite (show a ≤ b by linarith)
  have hy₁ := hsite (show (1983 : ℝ) / 11000 ≤ 21 / 110 by norm_num)
  have hy₂ := hsite (show (21 : ℝ) / 110 ≤ 2207 / 11000 by norm_num)
  have hz₁ := hsite (show (2985 : ℝ) / 11000 ≤ 31 / 110 by norm_num)
  have hz₂ := hsite (show (31 : ℝ) / 110 ≤ 921 / 3080 by norm_num)
  obtain ⟨h₁, h₂⟩ := lower_reflections hP ha ha' (by linarith) (by linarith)
  obtain ⟨h₃, h₄⟩ := upper_reflections hP hy hb' (by linarith)
  have hA : a = 1 / 11 := by linarith
  have hB : b = 1 / 10 := by linarith
  rw [← hA, ← hB]
  linarith

end Erdos361.Reciprocal
