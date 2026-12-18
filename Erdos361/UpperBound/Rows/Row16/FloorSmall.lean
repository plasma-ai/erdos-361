module

public import Erdos361.UpperBound.Rows.Row16.FloorTrimWindows
public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.T2.ActualHalfPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Joining the floor-rounded half pairs and the retained-prefix allowance -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row16

private theorem floor_quadratic_nonneg {l u t b c : ℝ} (hlu : l < u) (hlt : l ≤ t) (htu : t ≤ u)
    (hc : 0 ≤ 1 - 15 / 16 * c)
    (hl : 0 ≤ (b + c * l) * (1 + 15 / 16 * l) - l ^ 2)
    (hu : 0 ≤ (b + c * u) * (1 + 15 / 16 * u) - u ^ 2) :
    0 ≤ (b + c * t) * (1 + 15 / 16 * t) - t ^ 2 := by
  let f (z : ℝ) := (b + c * z) * (1 + 15 / 16 * z) - z ^ 2
  have hEq : (u - l) * f t =
      (u - t) * f l + (t - l) * f u + (1 - 15 / 16 * c) * (u - l) * (t - l) * (u - t) := by
    dsimp only [f]
    ring
  change 0 ≤ f t
  have hnon : 0 ≤ (u - l) * f t := by
    rw [hEq]
    exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr htu) hl)
      (mul_nonneg (sub_nonneg.mpr hlt) hu))
      (mul_nonneg (mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hlu.le))
        (sub_nonneg.mpr hlt)) (sub_nonneg.mpr htu))
  exact nonneg_of_mul_nonneg_right hnon (sub_pos.mpr hlu)

/-- The floor-rounded prefix allowance and the quarter charge are below the
row benchmark throughout the retained-cutoff band. -/
theorem floor_trim_retained_comparison {s A : ℝ} (hs₀ : 8 / 27 ≤ s) (hs₁ : s ≤ 256 / 825)
    (hA₀ : 1 - 3 * s ≤ A) (hA₁ : A ≤ 1 - 3 * s + 17 / 200) :
    (s - A) / 4 + max (Row17.prefixCap A) (A / 16) ≤ (2 * s - 1 / 6) / 7 := by
  let l := 1 - 3 * s
  let u := l + 17 / 200
  let b := s / 28 - 1 / 42
  have hL : 19 / 275 ≤ l := by dsimp only [l]; linarith only [hs₁]
  have hU : l ≤ 1 / 9 := by dsimp only [l]; linarith only [hs₀]
  have hLo : 0 ≤ (b + (1 / 4) * l) * (1 + 15 / 16 * l) - l ^ 2 := by
    have hEq : b + 1 / 4 * l = -1 / 84 + 5 / 21 * l := by dsimp only [b, l]; ring
    rw [hEq]
    exact floor_quadratic_nonneg (b := -1 / 84) (c := 5 / 21) (by norm_num) hL hU
      (by norm_num) (by norm_num) (by norm_num)
  have hHi : 0 ≤ (b + (1 / 4) * u) * (1 + 15 / 16 * u) - u ^ 2 := by
    have hEq : b + 1 / 4 * u = -61 / 5600 + 5 / 21 * u := by dsimp only [b, u, l]; ring
    rw [hEq]
    exact floor_quadratic_nonneg (b := -61 / 5600) (c := 5 / 21)
      (show 19 / 275 + (17 / 200 : ℝ) < 1 / 9 + 17 / 200 by norm_num)
      (add_le_add hL le_rfl) (add_le_add hU le_rfl) (by norm_num) (by norm_num) (by norm_num)
  have hloA : 0 ≤ A := (by norm_num : (0 : ℝ) ≤ 19 / 275).trans (hL.trans hA₀)
  have hhiA : A ≤ 1 / 4 := by linarith only [hA₁, hs₀]
  have hpoly : 0 ≤ (b + (1 / 4) * A) * (1 + 15 / 16 * A) - A ^ 2 :=
    floor_quadratic_nonneg (l := l) (u := u) (b := b) (c := 1 / 4)
      (by dsimp only [u]; linarith) hA₀ hA₁ (by norm_num) hLo hHi
  have hden : 0 < 1 + 15 / 16 * A := by linarith only [hloA]
  have hden' : 1 + 15 / 16 * A ≤ 1 + A - A ^ 2 / 4 := by
    nlinarith only [mul_nonneg hloA (sub_nonneg.mpr hhiA)]
  have hP : Row17.prefixCap A ≤ b + (1 / 4) * A := by
    unfold Row17.prefixCap
    exact (div_le_div_of_nonneg_left (sq_nonneg _) hden hden').trans
      ((div_le_iff₀ hden).mpr (sub_nonneg.mp hpoly))
  have hS : A / 16 ≤ b + (1 / 4) * A := by dsimp only [b]; linarith only [hs₁, hA₀]
  have h := max_le hP hS
  dsimp only [b] at h
  linarith only [h]

/-- The saturated-score comparison at the relaxed floor-rounding height. -/
def FloorSaturatedCap {U : Ultrafilter ℕ} (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a s : ℝ) : Prop :=
  ∀ (e : ℕ) (b : ZMod e) (C : Finset (ZMod e)), 7 ≤ e → Odd e → ¬ e ∣ 60 →
    b ≠ 0 → 0 ∈ C → 2 * C.card + 1 = e → b ∉ C + C →
    (∀ᶠ n : ℕ in U, (n : ZMod e) = b) →
    (∀ c ∈ C, LabelTail U S e c (1 - 2 * s + floorTrimLoss s a)) →
      P s ≤ (2 * s - 1 / 6) / 7

/-- Under strict row excess the floor-rounded pairs obey the uniform allowance
once the saturated quotient scores have been bounded. -/
theorem floor_pair_allowance_of_saturated {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n)) (hs₀ : 8 / 27 ≤ s) (hs₁ : s ≤ 256 / 825)
    (ha : a ≤ 17 / 200) (hex : (2 * s - 1 / 6) / 7 < P s)
    (hcap : FloorSaturatedCap (U := U) S P a s) :
    G15PairAllowance (U := U) S (fun n => leastPositive (S n))
      (fun n => floorTrimCount s ((leastPositive (S n) : ℝ) / n)) (fun n => ⌊s * n⌋₊) := by
  classical
  intro δ hδ
  let x (n : ℕ) := leastPositive (S n)
  let k (n : ℕ) := floorTrimCount s ((x n : ℝ) / n)
  let T (n : ℕ) := ⌊s * n⌋₊
  let W (n i : ℕ) := T n - i * x n
  let V (n i : ℕ) := T n - (k n - 1 - i) * x n
  let Bad (n i : ℕ) := i < k n ∧ (1 / 2 + δ) * (x n : ℝ) <
    ((rowResidues (S n) (x n) (W n i)).card : ℝ) + (rowResidues (S n) (x n) (V n i)).card
  let Good (n : ℕ) :=
    ∀ i < k n, ((rowResidues (S n) (x n) (W n i)).card : ℝ) +
      (rowResidues (S n) (x n) (V n i)).card ≤ (1 / 2 + δ) * (x n : ℝ)
  change ∀ᶠ n in U, Good n
  rcases U.em Good with hGood | hBad
  · exact hGood
  have hb : ∀ᶠ n in U, ∃ i, Bad n i := hBad.mono fun _ hn => by
    obtain ⟨i, hi⟩ := not_forall.mp hn
    exact ⟨i, (not_imp.mp hi).1, lt_of_not_ge (not_imp.mp hi).2⟩
  let I (n : ℕ) := Classical.epsilon (Bad n)
  have hI : ∀ᶠ n in U, Bad n (I n) := hb.mono fun _ h => Classical.epsilon_spec h
  have hPeriod : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n :=
    hS.mono fun _ hn => ⟨hn.2, Row2.leastPositive_mem hn.2⟩
  obtain ⟨hB, hH⟩ := floor_reverse_pair_budgets hP hs₀ hs₁ ha (hS.mono fun _ h => h.2)
  have hbudget : ∀ᶠ n in U, 2 * (W n (I n) + V n (I n)) + 1 ≤ n + x n := by
    filter_upwards [hB, hI] with n hn hi
    exact hn.2 (I n) hi.1
  have hheight (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in U,
      (W n (I n) : ℝ) + V n (I n) - 3 * (x n : ℝ) / 2 ≤ (1 - 2 * s + floorTrimLoss s a + ε) * n := by
    filter_upwards [hH ε hε, hI] with n hn hi
    rw [← Nat.cast_add]
    exact hn (I n) hi.1
  obtain ⟨e, b, C, he, ho, hno, hb0, hC0, hcard, hmiss, htarget, htail⟩ :=
    T2.actual_halfPair_tail_of_eventual_height hP (hS.mono fun _ h => h.1) hδ hPeriod
      hbudget hheight (hI.mono fun _ h => h.2)
  exact (hex.not_ge (hcap e b C he ho hno hb0 hC0 hcard hmiss htarget htail)).elim

/-- The floor-rounded small-minimum profile bound follows from its saturated
score and retained-prefix bounds. Both are used only under strict row excess. -/
theorem floor_small_profile_of_saturated {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n)) (hs₀ : 8 / 27 ≤ s) (hs₁ : s ≤ 256 / 825)
    (ha : a ≤ 17 / 200)
    (hcap : (2 * s - 1 / 6) / 7 < P s → FloorSaturatedCap (U := U) S P a s)
    (hretained : (2 * s - 1 / 6) / 7 < P s → ∀ A ∈ Set.Icc (0 : ℝ) (1 / 5),
      P A ≤ max (Row17.prefixCap A) (A / 16)) :
    P s ≤ (2 * s - 1 / 6) / 7 := by
  by_contra! hex
  have hpair := floor_pair_allowance_of_saturated hP hS hs₀ hs₁ ha hex (hcap hex)
  obtain ⟨A, hA₀, hA₁, hPA⟩ := floor_reverse_trim_bound hP hs₀ hs₁ ha (hS.mono fun _ h => h.2) hpair
  have hA₁' : A ≤ 1 - 3 * s + 17 / 200 := by linarith only [hA₁, ha]
  have hArange : A ∈ Set.Icc (0 : ℝ) (1 / 5) :=
    ⟨by linarith only [hA₀, hs₁], by linarith only [hA₁', hs₀]⟩
  have hR := floor_trim_retained_comparison hs₀ hs₁ hA₀ hA₁'
  linarith only [hPA, hretained hex A hArange, hR, hex]

end Erdos361.Row16
