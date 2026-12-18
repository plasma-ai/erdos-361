module

public import Erdos361.Exact.FourthProfileDefs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Erdos361.UpperBound.Anchors.A1.SixIndex
import Erdos361.UpperBound.Anchors.A1.SixTails
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Fixed quotients of the five-slot word at seven thirtieths

The mixed ranks and the two prefix widths leave a single equality
at order eleven. There, five sums of the full fibers reach the target.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared

/-- Every nonzero residue reaches four modulo eight in at most
four copies. The full prefix can occupy only the zero class. -/
theorem fourth_trim_eight {n : ℕ} {B C : Finset (ZMod 8)} (hd : 420 ∣ n)
    (hb : 0 ∈ B) (hc : 0 ∈ C)
    (hmiss : (n : ZMod 8) ∉ (4 : ℕ) • B + C) : B.card ≤ 1 := by
  have hm : (n : ZMod 8) = 0 ∨ (n : ZMod 8) = 4 := by
    have hn : n % 8 = 0 ∨ n % 8 = 4 := by omega
    rw [← ZMod.natCast_zmod_val (n : ZMod 8), ZMod.val_natCast]
    rcases hn with h | h <;> simp [h]
  have hfour : (4 : ℕ) • B = (B + B) + (B + B) := by
    change (2 + 2 : ℕ) • B = _
    rw [add_nsmul, two_nsmul]
  rw [hfour] at hmiss
  have hzero : (0 : ZMod 8) ∈ B + B := Finset.mem_add.mpr ⟨0, hb, 0, hb, zero_add _⟩
  have hno (r : ZMod 8) (h : r ∈ B + B) (hr : r + r = n) : False :=
    hmiss (Finset.mem_add.mpr ⟨_, Finset.mem_add.mpr ⟨r, h, r, h, hr⟩, 0, hc, add_zero _⟩)
  rcases hm with hn | hn
  · exact (hno 0 hzero (by rw [hn, zero_add])).elim
  suffices B ⊆ {0} by simpa using Finset.card_le_card this
  intro r hr
  rw [Finset.mem_singleton]
  have h : ∀ z : ZMod 8, z = 0 ∨ z = 4 ∨ z + z = 4 ∨ z + z + (z + z) = 4 := by decide +kernel
  have hm : r ∈ B + B := Finset.mem_add.mpr ⟨r, hr, 0, hb, add_zero _⟩
  rcases h r with h | h | h | h
  · exact h
  · exact (hmiss (Finset.mem_add.mpr ⟨_, Finset.mem_add.mpr ⟨r, hm, 0, hzero,
      (add_zero _).trans (h.trans hn.symm)⟩, 0, hc, add_zero _⟩)).elim
  · exact (hno r hm (h.trans hn.symm)).elim
  · exact (hno _ (Finset.mem_add.mpr ⟨r, hr, r, hr, rfl⟩) (h.trans hn.symm)).elim

/-- Interpolate the label count from the minimum scales 1/10
and 7/60. Equality is possible only at the first endpoint. -/
theorem fourth_trim_ranks {e j k : ℕ} {a w : ℝ} (he : 0 < e) (hd : ¬ e ∣ 420)
    (hk : 1 ≤ k) (hkj : k ≤ j) (hr : 4 * j + k ≤ e + 3) (h₈ : e = 8 → j ≤ 1)
    (ha : 1 / 10 ≤ a) (ht : (e : ℝ) / 30 ≤ j * (7 / 30 - a))
    (hw : (e : ℝ) * w ≤ j * a)
    (hp : (e : ℝ) * (1 / 30 - w) ≤ k * max 0 (7 / 30 - 2 * a)) :
    e = 11 ∧ j = 3 ∧ a = 1 / 10 ∧ 11 * w = 3 * a := by
  have he₈ : 8 ≤ e := by
    by_contra! h
    interval_cases e <;> exact hd (by decide)
  have he₁₀ : e ≠ 10 := fun h => hd (h ▸ (by decide : 10 ∣ 420))
  have he₁₂ : e ≠ 12 := fun h => hd (h ▸ (by decide : 12 ∣ 420))
  have he₁₄ : e ≠ 14 := fun h => hd (h ▸ (by decide : 14 ∣ 420))
  have hj : 7 * (j : ℝ) < 2 * e := by exact_mod_cast (show 7 * j < 2 * e by omega)
  have hu : a < 7 / 60 := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left (show 7 / 30 - a ≤ 7 / 60 by linarith)
      (Nat.cast_nonneg (α := ℝ) j)]
  rw [max_eq_right (by linarith : 0 ≤ 7 / 30 - 2 * a)] at hp
  have hmid : (j : ℝ) < 2 * k := by
    by_contra! h
    linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu.le)]
  have hlow : e ≤ 3 * j + k := by
    exact_mod_cast (show (e : ℝ) ≤ 3 * j + k by
      linarith [mul_nonneg (sub_nonneg.mpr hmid.le) (sub_nonneg.mpr ha)])
  obtain ⟨rfl, rfl, rfl⟩ : e = 11 ∧ j = 3 ∧ k = 2 := by omega
  norm_num at hw hp
  exact ⟨rfl, rfl, by linarith, by linarith⟩

/-- Five sums of three labels cover the group of order eleven.
At equality the projected fibers have negligible total deficit. -/
theorem fourth_trim_eleven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a w : ℝ} {T : ℕ → ℕ} {B : Finset (ZMod 11)}
    (hP : StandingProfile U S P a) (ha : a = 1 / 10) (hw : 11 * w = 3 * a)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 (7 / 30)))
    (hz : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
      U (𝓝 w))
    (hb : 0 ∈ B) (hj : B.card = 3)
    (hfix : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ leastPositive (S n) ∈ S n ∧
      11 ∣ leastPositive (S n) ∧ (rowResidues (S n) (leastPositive (S n)) (T n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 11) = B) : False := by
  have htail := A1.pair_tail (by decide : 0 < 11) hP.le_atTop hT hP.scale hz hfix
    (m := 2) (q := 1) (H₀ := 1) (by norm_num [hj]; linarith) (by norm_num [hj]; linarith)
  have hfull : (5 : ℕ) • B = Finset.univ := by
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    have h := cauchyDavenportMulti 11 5 (fun _ => B) (by norm_num) fun _ => ⟨0, hb⟩
    rw [A1.sumFinset_const] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hj, smul_eq_mul] at h
    have hc := Finset.card_le_univ ((5 : ℕ) • B)
    rw [ZMod.card] at hc
    exact Finset.eq_univ_of_card _ (by rw [ZMod.card]; omega)
  obtain ⟨n, hn, ho⟩ := (htail.and hP.omits).exists
  exact ho (hn n (by rw [show 2 * 2 + 1 = (5 : ℕ) by decide, hfull]; exact Finset.mem_univ _)
    (one_mul _).le)

end Erdos361.Reciprocal
