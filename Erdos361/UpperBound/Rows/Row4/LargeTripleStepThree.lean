module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A2.Elementary
import Erdos361.UpperBound.Anchors.A2.Z2
import Erdos361.UpperBound.Rows.Row4.LargeTripleClasses
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The step-three donor in the large triple of Row 4

The four L1 leaves use a single pair and twenty-four, twenty-one or twenty excluded bins.
Adjacent exclusions from the same block are counted together here.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row4

open Shared

set_option maxHeartbeats 600000 in
/-- The L1 box witnesses eliminate the step-three donor with nonzero residue. -/
theorem largeTriple_stepThree_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a w p : ℝ} (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 1 / 9 ≤ a) (_ha' : a ≤ 16 / 135) (hH : 1 / 12 < P (23 / 60))
    (hp : 1 / 12 - 5 / 8 * a < p) (hw : 3 * p ≤ w) (_hw' : w ≤ 6 * p)
    (hw'' : w ≤ 23 / 60 - 3 * a) {ρ : ZMod 3} (hρ : ρ ≠ 0)
    (hfill : ∀ h : ℕ, 2 ≤ h → ∀ L R : ℝ, h * a + 2 * w - 6 * p < L →
      R < h * a + (h - 2) * w + 6 * p →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod 3) = h * ρ → L * n ≤ z →
      (z : ℝ) ≤ R * n → z ∈ S n) :
    P (23 / 60) ≤ 1 / 12 := by
  classical
  obtain ⟨Q, hQ, hsum⟩ := exists_classMass hP.toIsProfile (d := 3)
  have h420 := h4620.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  have hcap := A2.windowPairCap_least hP h420 hH (by linarith)
  have hn0 : ∀ᶠ n : ℕ in U, (n : ZMod 3) = 0 := h4620.mono fun n hn =>
    (ZMod.natCast_eq_zero_iff n 3).mpr ((by norm_num : 3 ∣ 4620).trans hn)
  let E (i : ℕ) : ℝ := 23 / 60 - i * a / 15
  have hclasses : ∀ r : ZMod 3, r ≠ 0 → 2 * r ≠ 0 ∧ 2 * r ≠ r ∧
      (∀ q : ZMod 3, q = 0 ∨ q = r ∨ q = 2 * r) := by decide
  obtain ⟨h₂₀, h₂₁, hall⟩ := hclasses ρ hρ
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, ρ, 2 * ρ} := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hall q
  have hsumQ (t : ℝ) : P t = Q 0 t + Q ρ t + Q (2 * ρ) t := by
    rw [hsum, huniv, Finset.sum_insert (by simp [hρ.symm, h₂₀.symm]),
      Finset.sum_insert (by simp [h₂₁.symm]), Finset.sum_singleton]
    ring
  have hwidth (r : ZMod 3) (i j : ℕ) (hij : i ≤ j) :
      Q r (E i) - Q r (E j) ≤ ((j : ℝ) - i) * a / 45 := by
    have hcast : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
    have h := mul_le_mul_of_nonneg_right hcast (show 0 ≤ a by linarith)
    have hwidth := A2.classMass_len (by decide : 0 < 3) (hQ r) hP.le_atTop (E j) (E i)
      (by dsimp only [E]; linarith only [h])
    dsimp only [E] at hwidth
    norm_num at hwidth
    linarith only [hwidth]
  have hforbid (r k h i j : ℕ) (hk : 0 < k) (hh : 2 ≤ h) (hmod : (k * r + h) % 3 = 0)
      (hlo : 1 - (h * a + (h - 2) * w + 6 * p) ≤ k * E j)
      (hhi : k * E i ≤ 1 - (h * a + 2 * w - 6 * p)) (hu : k * E i ≤ 1) :
      Q (r * ρ) (E i) ≤ Q (r * ρ) (E j) := by
    have hz := (ZMod.natCast_eq_zero_iff (k * r + h) 3).mpr (Nat.dvd_of_mod_eq_zero hmod)
    push_cast at hz
    have hlabel := hn0.mono fun n hn => (show (n : ZMod 3) = k * ((r : ZMod 3) * ρ) + h * ρ by
      rw [hn]
      linear_combination -ρ * hz)
    exact classMass_le_of_block hP (by decide) (hQ _) (hfill h hh) hlabel hk hlo hhi hu
  have hpairs (i j : ℕ) (hi : 0 ≤ E i) (hj : 0 ≤ E j) (hbudget : 2 * (E i + E j) ≤ 1 + a)
      (hbottom : E (j + 15) ≤ a) :
      P (23 / 60) ≤ a / 2 + (P (E 0) - P (E i)) + (P (E (i + 15)) - P (E j)) := by
    have hshift (r : ℕ) : E r - a = E (r + 15) := by dsimp only [E]; push_cast; ring
    have h := hcap (E i) (E j) hi hj hbudget
    simp only [windowMass, hshift,
      profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ hbottom, sub_zero] at h
    have hE : E 0 = 23 / 60 := by norm_num [E]
    linarith only [h, congrArg P hE]
  have hpL : 1 / 108 ≤ p := by linarith
  have hpU : p ≤ 1 / 60 := by linarith
  have hwL : 1 / 36 ≤ w := by linarith
  have hwU : w ≤ 1 / 20 := by linarith
  rcases le_or_gt a (31 / 270) with ha₁ | ha₁
  · have hmain := hpairs 3 26 (by norm_num [E]; linarith) (by norm_num [E]; linarith)
      (by norm_num [E]; linarith) (by norm_num [E]; linarith)
    have ht₀ := hwidth 0 0 3 (by decide)
    have ht₁ := hforbid 1 1 5 0 3 (by decide) (by decide) (by decide)
      (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E])
    have ht₂ := hforbid 2 2 2 1 3 (by decide) (by decide) (by decide)
      (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
    have ht₂' := hwidth (2 * ρ) 0 1 (by decide)
    have hg₀ := hforbid 0 1 6 18 23 (by decide) (by decide) (by decide)
      (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
    have hg₁ := hforbid 1 2 4 18 23 (by decide) (by decide) (by decide)
      (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
    have hg₂ := hwidth (2 * ρ) 18 23 (by decide)
    have hg r := hforbid r 3 3 23 26 (by decide) (by decide) (by omega)
      (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
    have hh₀ := hg 0
    have hh₁ := hg 1
    have hh₂ := hg 2
    rw [hsumQ (E 0), hsumQ (E 3), hsumQ (E (3 + 15)), hsumQ (E 26)] at hmain
    norm_num at ht₀ ht₁ ht₂ ht₂' hg₀ hg₁ hg₂ hh₀ hh₁ hh₂ hmain
    linarith
  · rcases le_or_gt p (7 / 540) with hp₁ | hp₁
    · have hmain := hpairs 3 25 (by norm_num [E]; linarith) (by norm_num [E]; linarith)
        (by norm_num [E]; linarith) (by norm_num [E]; linarith)
      have ht₀ := hwidth 0 0 3 (by decide)
      have ht₁ := hforbid 1 1 5 0 3 (by decide) (by decide) (by decide)
        (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E])
      have ht₂ := hforbid 2 2 2 1 3 (by decide) (by decide) (by decide)
        (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
      have ht₂' := hwidth (2 * ρ) 0 1 (by decide)
      have hg₀ := hforbid 0 1 6 18 22 (by decide) (by decide) (by decide)
        (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
      have hg₁ := hforbid 1 2 4 18 22 (by decide) (by decide) (by decide)
        (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
      have hg₂ := hwidth (2 * ρ) 18 22 (by decide)
      have hg r := hforbid r 3 3 22 24 (by decide) (by decide) (by omega)
        (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
      have hh₀ := hg 0
      have hh₁ := hg 1
      have hh₂ := hg 2
      have hi₀ := hforbid 0 1 6 24 25 (by decide) (by decide) (by decide)
        (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
      have hi₁ := hwidth ρ 24 25 (by decide)
      have hi₂ := hforbid 2 2 5 24 25 (by decide) (by decide) (by decide)
        (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
      rw [hsumQ (E 0), hsumQ (E 3), hsumQ (E (3 + 15)), hsumQ (E 25)] at hmain
      norm_num at ht₀ ht₁ ht₂ ht₂' hg₀ hg₁ hg₂ hh₀ hh₁ hh₂ hi₀ hi₁ hi₂ hmain
      linarith
    · have hmain := hpairs 4 24 (by norm_num [E]; linarith) (by norm_num [E]; linarith)
        (by norm_num [E]; linarith) (by norm_num [E]; linarith)
      have ht₀ := hwidth 0 0 4 (by decide)
      have ht₁ := hforbid 1 1 5 0 4 (by decide) (by decide) (by decide)
        (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E])
      have ht₂ := hforbid 2 2 2 0 4 (by decide) (by decide) (by decide)
        (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E])
      have hg₀ := hforbid 0 1 6 19 22 (by decide) (by decide) (by decide)
        (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
      have hg₁ := hforbid 1 2 4 19 22 (by decide) (by decide) (by decide)
        (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
      have hg₂ := hwidth (2 * ρ) 19 22 (by decide)
      have hg r := hforbid r 3 3 22 24 (by decide) (by decide) (by omega)
        (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
      have hh₀ := hg 0
      have hh₁ := hg 1
      have hh₂ := hg 2
      rw [hsumQ (E 0), hsumQ (E 4), hsumQ (E (4 + 15)), hsumQ (E 24)] at hmain
      norm_num at ht₀ ht₁ ht₂ hg₀ hg₁ hg₂ hh₀ hh₁ hh₂ hmain
      linarith

end Erdos361.Row4
