module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Exact.FourLargeProjection
import Erdos361.UpperBound.Rows.Row13.LargeLimit
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-!
# The projected quarter bound at large minima

The period is either the least positive element or twice that
element. Its last window captures the full prefix mass. A bounded
quotient order loses density in the physical count, while an
unbounded order loses density in the projection.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- No period smaller than three quarters of the cutoff can carry
the full quarter mass in its last window and admit three copies. -/
theorem four_large_period {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s b : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 30 ∣ n ∧ ¬ 4 ∣ n) (ha : s / 3 ≤ a) (hm : s / 4 ≤ P s)
    (hy : IsActualPeriod U S y b) (hw : s - b ≤ a) (hb : b < 3 * s / 4)
    (ht : 3 * s < 1 + b) : False := by
  let x (n : ℕ) := leastPositive (S n)
  let E (n : ℕ) := ⌊s * n⌋₊
  let N (n : ℕ) := semigroupPrefixCard (S n) (E n)
  let Q (n : ℕ) := (rowResidues (S n) (y n) (E n)).card
  have hs : 0 < s := by linarith [hy.pos]
  have hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a) := hP.scale
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le hs.le))
  have hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 (P s)) := hP.tendsto s
  have hQ : Tendsto (fun n => (Q n : ℝ) / n) U (𝓝 (P s)) := by
    have h := Shared.projectedPrefixLimit U S P y b hP.toIsProfile hy E s hE
    have h0 := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ hw
    simpa only [windowMass, h0, sub_zero] using h
  have hNx : ∀ᶠ n in U, x n ≤ E n := by
    filter_upwards [hN.eventually (lt_mem_nhds (show 0 < P s by linarith))] with n hn
    have hmass : 0 < (N n : ℝ) := by
      by_contra! h
      exact hn.not_ge (div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _))
    exact (Shared.leastPositive_le_of_semigroupPrefixCard_pos (Nat.cast_pos.mp hmass)).2
  have hbudget := ((hE.const_mul 3).sub hy.tendsto).eventually
    (gt_mem_nhds (show 3 * s - b < 1 by linarith))
  have hchoice : ∀ᶠ n in U, ∃ e : ℕ, 0 < e ∧ 3 * e * Q n ≤ (e + 1) * y n ∧
      N n * e ≤ (3 * e - 1) / 8 * (E n - x n + e) := by
    filter_upwards [hS, hP.omits, hy.mem, hy.tendsto.eventually (lt_mem_nhds hy.pos),
      hP.le_atTop (eventually_gt_atTop 0), hbudget] with n hnS hskip hyn hpos hn hbud
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hy' : 0 < y n := by
      rw [lt_div_iff₀ hn', zero_mul] at hpos
      exact_mod_cast hpos
    rw [mul_div_assoc', ← sub_div, div_lt_iff₀ hn', one_mul] at hbud
    apply four_large_projection hnS.1 hnS.2 hyn hy' hskip
    exact_mod_cast (show 3 * (E n : ℝ) < n + y n by linarith)
  obtain ⟨T, hT, hchoose⟩ := hchoice.exists_mem
  choose! k hk using hchoose
  have hrows := (eventually_mem_set.mpr hT).mono hk
  rcases Row13.eventually_const_or_tendsto_atTop U k with ⟨d, hd⟩ | hlarge
  · obtain ⟨n, hn, hkn⟩ := (hrows.and hd).exists
    rw [hkn] at hn
    have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hn.1
    let r := (3 * d - 1) / 8
    have hr : (8 : ℝ) * r < 3 * d := by
      exact_mod_cast (show 8 * r < 3 * d by unfold r; omega)
    have hwidth : Tendsto (fun n => (E n : ℝ) / n - (x n : ℝ) / n + (d : ℝ) / n) U
        (𝓝 (s - a)) := by
      simpa only [add_zero] using (hE.sub hx).add
        ((tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)).mono_left hP.le_atTop)
    have hlim := le_of_tendsto_of_tendsto (hN.const_mul (d : ℝ)) (hwidth.const_mul (r : ℝ)) (by
      filter_upwards [hrows, hd, hNx] with n hn hkn hxE
      rw [hkn] at hn
      rw [← sub_div, ← add_div, mul_div_assoc', mul_div_assoc']
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      rw [← Nat.cast_sub hxE, ← Nat.cast_add]
      exact_mod_cast (by simpa only [Nat.mul_comm d, r] using hn.2.2 :
        d * N n ≤ r * (E n - x n + d)))
    nlinarith only [hlim, mul_le_mul_of_nonneg_left hm hd0.le,
      mul_lt_mul_of_pos_right hr hs, mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) r)]
  · have hlim := Row13.mass_le_of_unbounded_index (L := 1) hP.le_atTop hQ hy.tendsto hlarge
      (hrows.mono fun n hn => ⟨hn.1, by rw [one_mul]; exact_mod_cast hn.2.1⟩)
    linarith

end Erdos361.Reciprocal
