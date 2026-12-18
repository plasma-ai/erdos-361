module

public import Erdos361.UpperBound.Rows.Row22.Assembly
public import Erdos361.UpperBound.Rows.T7.LevPrefix
import Erdos361.UpperBound.Rows.Row22.Ceilings
import Erdos361.UpperBound.Rows.Row22.PrimeReceiver
import Erdos361.UpperBound.Rows.T7.AdjacentPeriods
public import Erdos361.UpperBound.Rows.T7.Caps
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The adjacent-period argument for the tiny scales of row 22 -/

@[expose] public section

open Filter

namespace Erdos361.Row22

open Shared

/-- The zero-label ceilings used in the tiny-scale comparison. -/
def TinyCeilings : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ ¬ 11 ∣ n) → 91 / 240 ≤ s → s ≤ 27 / 70 →
    0 ≤ a → a ≤ 1 / 285 → (4 * s - 3 / 5) / 11 < P s →
    ¬ LabelTail U S 8 0 (7 / 20) ∧ ¬ LabelTail U S 9 0 (7 / 20) ∧
    ¬ LabelTail U S 11 0 (1 - 2 * s) ∧ ¬ LabelTail U S 13 0 (1 / 5)

/-- The pair cap at the tail height `5/12` is enough at tiny scales. -/
def TinyPairCap : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ ¬ 11 ∣ n) → 91 / 240 ≤ s → s ≤ 27 / 70 →
    0 ≤ a → a ≤ 1 / 285 → (4 * s - 3 / 5) / 11 < P s →
    ∀ (y : ℕ → ℕ) (Y u v : ℝ), IsActualPeriod U S y Y → 0 ≤ u → 0 ≤ v →
    2 * (u + v) ≤ 1 + Y → u + v ≤ 5 / 12 + 3 * Y / 2 →
    windowMass P Y u + windowMass P Y v ≤ Y / 2

private noncomputable def tinyCenter (s : ℝ) : ℝ := (2 / 9) * (2 * s - 5 / 12 + (1 / 285) / 4)

private theorem levIndex_between {t C : ℝ} {lo hi : ℕ} (ht : 0 < t) (hC : 0 ≤ C)
    (hlo : (lo : ℝ) * t ≤ C) (hhi : C < ((hi : ℝ) + 1) * t) :
    lo ≤ ⌊C / t⌋₊ ∧ ⌊C / t⌋₊ ≤ hi := by
  refine ⟨Nat.le_floor ((le_div_iff₀ ht).mpr hlo), Nat.le_of_lt_succ ?_⟩
  apply (Nat.floor_lt (div_nonneg hC ht.le)).mpr
  rw [Nat.cast_succ]
  exact (div_lt_iff₀ ht).mpr hhi

/-- The remaining prefix and the mean period fit the ramp throughout the adjacent-period strip. -/
private theorem tiny_sum_le {s m : ℝ} (hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70)
    (hm₁ : tinyCenter s ≤ m) (hm₂ : m ≤ tinyCenter s + (1 / 285) / 2) :
    m + max (T7.levPrefix (7 / 20) (7 / 20) (1 / 5) (s - 4 * m))
      (T7.levBound (s - 4 * m) (1 - 2 * s) / 11) ≤ (4 * s - 3 / 5) / 11 := by
  simp only [tinyCenter] at hm₁ hm₂
  let t := s - 4 * m
  let budget := (4 * s - 3 / 5) / 11 - m
  have ht₁ : 107 / 1710 ≤ t := by dsimp only [t]; linarith
  have ht₂ : t ≤ 613 / 8208 := by dsimp only [t]; linarith
  have ht : 0 < t := by linarith
  have h1 : T7.levBound t 1 ≤ budget := by
    obtain ⟨hlo, hhi⟩ := levIndex_between (lo := 13) (hi := 15) ht zero_le_one
      (by norm_num; linarith) (by norm_num; linarith)
    unfold T7.levBound
    generalize ⌊(1 : ℝ) / t⌋₊ = k at hlo hhi ⊢
    interval_cases k <;> norm_num [t, budget] <;> linarith only [hs₁, hs₂, hm₁, hm₂]
  have h16 : t / 16 ≤ budget := by dsimp only [t, budget]; linarith
  have h8 : T7.levBound t (7 / 20) / 8 ≤ budget := by
    obtain ⟨hlo, hhi⟩ := levIndex_between (lo := 4) (hi := 5) ht (by norm_num : (0 : ℝ) ≤ 7 / 20)
      (by norm_num; linarith) (by norm_num; linarith)
    unfold T7.levBound
    generalize ⌊(7 / 20 : ℝ) / t⌋₊ = k at hlo hhi ⊢
    interval_cases k <;> norm_num [t, budget] <;> linarith only [hs₁, hs₂, hm₁, hm₂]
  have h9 : T7.levBound t (7 / 20) / 9 ≤ budget := by
    have h0 := (T7.levBound_pos_le ht (show (0 : ℝ) ≤ 7 / 20 by norm_num)).1.le
    linarith only [h8, h0]
  have h11 : T7.levBound t (1 - 2 * s) / 11 ≤ budget := by
    obtain ⟨hlo, hhi⟩ := levIndex_between (lo := 3) (hi := 3) ht (by linarith : 0 ≤ 1 - 2 * s)
      (by norm_num; linarith) (by norm_num; linarith)
    rw [T7.levBound, le_antisymm hhi hlo]
    norm_num [t, budget]
    linarith only [hs₁, hs₂, hm₁, hm₂]
  have h13 : T7.levBound t (1 / 5) / 13 ≤ budget := by
    obtain ⟨hlo, hhi⟩ := levIndex_between (lo := 2) (hi := 3) ht (by norm_num : (0 : ℝ) ≤ 1 / 5)
      (by norm_num; linarith) (by norm_num; linarith)
    unfold T7.levBound
    generalize ⌊(1 / 5 : ℝ) / t⌋₊ = k at hlo hhi ⊢
    interval_cases k <;> norm_num [t, budget] <;> linarith only [hs₁, hs₂, hm₁, hm₂]
  have hprefix : max (T7.levPrefix (7 / 20) (7 / 20) (1 / 5) t)
      (T7.levBound t (1 - 2 * s) / 11) ≤ budget :=
    max_le (max_le (max_le h1 h16) (max_le h8 (max_le h9 h13))) h11
  dsimp only [t, budget] at hprefix
  linarith only [hprefix]

/-- The tiny range follows from the two-period pair cap and the zero-label ceilings. -/
theorem tiny_of_pairs_and_ceilings (hpair : TinyPairCap) (hceil : TinyCeilings) : Range 0 (1 / 285) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have hpos : 0 < P s := by linarith
  have h420 := hclass.mono fun _ h => h.1
  have hx := T7.eventually_pos_leastPositive hP.toIsProfile hpos
  obtain ⟨m, hm₁, hm₂, hw⟩ := T7.profile_le_of_adjacentPeriods hP hx
    (r := tinyCenter s) (h := 1 / 285) (s := s) (c := 5 / 12) ha₁ ha₂
    (by unfold tinyCenter; linarith) (by unfold tinyCenter; linarith)
    (by unfold tinyCenter; linarith) (by unfold tinyCenter; linarith)
    (hpair U S P a s hP hclass hs₁ hs₂ ha₁ ha₂ hex)
  obtain ⟨h8, h9, h11, h13⟩ := hceil U S P a s hP hclass hs₁ hs₂ ha₁ ha₂ hex
  have ht : 0 < s - 4 * m := by unfold tinyCenter at hm₂; linarith
  have hp := T7.levPrefix_le_of_ceilings hP h420 ht (by norm_num) (by norm_num) (by linarith)
    (by norm_num) h8 h9 h11 h13
  linarith only [hex, hw, hp, tiny_sum_le hs₁ hs₂ hm₁ hm₂]

/-- The ramp ceilings provide the four zero-label exclusions at tiny scales. -/
theorem tiny_ceilings : TinyCeilings := by
  intro U S P a s hP hclass hs₁ hs₂ ha₀ _ hex
  have h420 := hclass.mono fun _ h => h.1
  exact ⟨not_labelTail_eight_nine (Or.inl rfl) hP h420 hs₁ hs₂ ha₀ hex,
    not_labelTail_eight_nine (Or.inr rfl) hP h420 hs₁ hs₂ ha₀ hex,
    not_labelTail_eleven hP hs₁ hs₂ hex, not_labelTail_thirteen hP hs₁ hs₂ hex⟩

/-- The tiny range follows from its pair cap. -/
theorem tiny_of_pairs (hpair : TinyPairCap) : Range 0 (1 / 285) :=
  tiny_of_pairs_and_ceilings hpair tiny_ceilings

/-- The ramp cap at its tiny cell proves the tiny range. -/
theorem tiny_of_capRamp (hcap : T7.CapRamp) : Range 0 (1 / 285) := by
  apply tiny_of_pairs
  intro U S P a s hP hclass hs₁ hs₂ ha₀ _ hex y Y u v hy hu hv hbudget htail
  exact hcap U S P a s (5 / 12) 0 y Y hP hclass hs₁ hs₂ hex (Or.inr ⟨rfl, rfl⟩)
    ha₀ hy u v hu hv hbudget (by linarith)

/-- The row 22 ramp at least scale at most 1/285. -/
theorem tiny : Range 0 (1 / 285) :=
  tiny_of_capRamp capRamp

end Erdos361.Row22
