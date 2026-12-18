module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Exact.FifthsEight
import Erdos361.UpperBound.Anchors.A7.Projection
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row13.LargeLimit
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The middle range of minimum scales at two fifths

Project the prefix modulo twice the minimum. Three copies miss the
target. At bounded quotient order other than eight the support has
density at most four elevenths, too small for the physical prefix.
At unbounded order the projected mass costs at most two thirds of
the minimum scale.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

/-- The only quotient that can carry the required mass has order eight. -/
private theorem fifths_mid_support {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 2 / 15 ≤ a) (hb : a < 3 / 20) (hm : P (2 / 5) = 1 / 10) :
    ∀ᶠ n in U, 8 ∣ 2 * leastPositive (S n) ∧
      let C := Row13.largeSupport (S n) (2 * leastPositive (S n)) ⌊(2 : ℝ) / 5 * n⌋₊ 8
      C.card ≤ 3 ∧ (n : ZMod 8) ∉ C + C + C := by
  let x (n : ℕ) := leastPositive (S n)
  let E (n : ℕ) := ⌊(2 : ℝ) / 5 * n⌋₊
  let N (n : ℕ) := semigroupPrefixCard (S n) (E n)
  let Q (n : ℕ) := (rowResidues (S n) (2 * x n) (E n)).card
  have hx := leastPositive_actualPeriod hP (by linarith)
  have hxlim : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a) := hx.tendsto
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 (2 / 5)) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le (by norm_num)))
  have hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 (P (2 / 5))) := hP.tendsto _
  have hQ : Tendsto (fun n => (Q n : ℝ) / n) U (𝓝 (P (2 / 5))) := by
    have hy : IsActualPeriod U S (fun n => 2 * x n) (2 * a) := by
      refine ⟨hx.mem.mono fun n hn => ?_, ?_, by linarith⟩
      · rw [two_mul]
        exact (S n).add_mem hn hn
      · simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hxlim.const_mul 2
    have h := Shared.projectedPrefixLimit U S P _ _ hP.toIsProfile hy E _ hE
    have h0 := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
      (2 / 5 - 2 * a) (by linarith)
    simpa only [windowMass, h0, sub_zero] using h
  have hbudget := ((hE.const_mul 3).sub (hxlim.const_mul 2)).eventually
    (gt_mem_nhds (show 3 * (2 / 5) - 2 * a < 1 by linarith))
  by_contra h8
  have hchoice : ∀ᶠ n in U, ∃ e : ℕ, 0 < e ∧ 3 * e * Q n ≤ 2 * (e + 1) * x n ∧
      11 * N n ≤ 4 * (E n - x n + e) := by
    filter_upwards [hS, hP.omits, hx.mem, hP.le_atTop (eventually_gt_atTop 0), hbudget,
      Ultrafilter.eventually_not.mpr h8] with n hnS hskip hxn hn hbud hbad
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_lt_iff₀ hn', one_mul] at hbud
    have hbound : 3 * E n < n + 2 * x n := by
      exact_mod_cast (show 3 * (E n : ℝ) < n + 2 * x n by linarith)
    obtain ⟨e, he, hex, hen, -, hmiss, hcard, hcap⟩ :=
      A7.triple_projection hxn hnS.2 hskip hbound
    have he8 : e ≠ 8 := by
      rintro rfl
      exact hbad ⟨hex, Nat.le_of_mul_le_mul_left hcard (by decide), hmiss⟩
    have he30 : ¬ e ∣ 30 := fun h => hen (h.trans hnS.1)
    let C := Row13.largeSupport (S n) (2 * x n) (E n) e
    have hd : 11 * C.card ≤ 4 * e := by
      change 3 * C.card ≤ e + 1 at hcard
      by_cases h : 11 ≤ e
      · omega
      have h' : e ≤ 10 := by omega
      interval_cases e <;> omega
    refine ⟨e, he, ?_, ?_⟩
    · calc
        3 * e * Q n = 3 * (Q n * e) := by ring
        _ ≤ 3 * (C.card * (2 * x n)) := Nat.mul_le_mul_left _ hcap
        _ = 3 * C.card * (2 * x n) := (Nat.mul_assoc _ _ _).symm
        _ ≤ (e + 1) * (2 * x n) := Nat.mul_le_mul_right _ hcard
        _ = 2 * (e + 1) * x n := by ring
    · apply Nat.le_of_mul_le_mul_left _ he
      calc
        e * (11 * N n) = 11 * (N n * e) := by ring
        _ ≤ 11 * (C.card * (E n - x n + e)) :=
          Nat.mul_le_mul_left _ (A7.prefix_card_mul_le he hex)
        _ = 11 * C.card * (E n - x n + e) := (Nat.mul_assoc _ _ _).symm
        _ ≤ 4 * e * (E n - x n + e) := Nat.mul_le_mul_right _ hd
        _ = e * (4 * (E n - x n + e)) := by ring
  obtain ⟨T, hT, hchoose⟩ := hchoice.exists_mem
  choose! k hk using hchoose
  have hrows := (eventually_mem_set.mpr hT).mono hk
  rcases Row13.eventually_const_or_tendsto_atTop U k with ⟨d, hd⟩ | hlarge
  · have hwidth : Tendsto (fun n => (E n : ℝ) / n - (x n : ℝ) / n + (d : ℝ) / n) U
        (𝓝 (2 / 5 - a)) := by
      simpa only [add_zero] using (hE.sub hxlim).add
        ((tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)).mono_left hP.le_atTop)
    have hlim := le_of_tendsto_of_tendsto (hN.const_mul 11) (hwidth.const_mul 4) (by
      filter_upwards [hrows, hd, hxlim.eventually_lt hE (by linarith : a < 2 / 5)]
        with n hn hkn hlt
      have hxE : x n ≤ E n := by
        by_contra! h
        exact hlt.not_ge (div_le_div_of_nonneg_right (by exact_mod_cast h.le) (Nat.cast_nonneg _))
      rw [hkn] at hn
      rw [← sub_div, ← add_div, mul_div_assoc', mul_div_assoc']
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      rw [← Nat.cast_sub hxE, ← Nat.cast_add]
      exact_mod_cast hn.2.2)
    linarith
  · have hlim := Row13.mass_le_of_unbounded_index (L := 2) hP.le_atTop hQ hxlim hlarge
      (hrows.mono fun n hn => ⟨hn.1, by exact_mod_cast hn.2.1⟩)
    linarith

/-- At two fifths the middle range of minimum scales cannot attain
the quarter bound. -/
theorem fifths_mid {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 2 / 15 ≤ a) (hb : a < 3 / 20) (hm : P (2 / 5) = 1 / 10) : False :=
  fifths_eight hP hS ha hm (fifths_mid_support hP hS ha hb hm)

end Erdos361.Reciprocal
