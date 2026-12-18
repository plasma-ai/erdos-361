module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two adjacent periods at small minimum scale

Choose two adjacent multiples of the least member when its scale is positive.
When the least scale is zero, rounding a fixed target height up to a multiple of
the least member gives a period at that height. The two periods supply four paired
windows.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.T7

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Positive prefix mass supplies an eventually positive least member. -/
theorem eventually_pos_leastPositive (hP : IsProfile U S P) {s : ℝ} (hs : 0 < P s) :
    ∀ᶠ n in (U : Filter ℕ), 0 < leastPositive (S n) := by
  filter_upwards [(hP.tendsto s).eventually (lt_mem_nhds hs)] with n hn
  change 0 < (semigroupPrefixCard (S n) ⌊s * n⌋₊ : ℝ) / n at hn
  have h := (div_pos_iff.mp hn).resolve_right fun hb => (Nat.cast_nonneg n).not_gt hb.2
  exact (leastPositive_le_of_semigroupPrefixCard_pos (Nat.cast_pos.mp h.1)).1

/-- At zero minimum scale, rounding to multiples of the least member gives any positive period. -/
private theorem exists_period_of_zero (hP : StandingProfile U S P 0)
    (hx : ∀ᶠ n in (U : Filter ℕ), 0 < leastPositive (S n)) {r : ℝ} (hr : 0 < r) :
    ∃ y, IsActualPeriod U S y r := by
  let x (n : ℕ) := leastPositive (S n)
  let A (n : ℕ) := ⌊r * n⌋₊
  let y (n : ℕ) := (A n / x n + 1) * x n
  have hA : Tendsto (fun n : ℕ => (A n : ℝ) / n) U (𝓝 r) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hr.le))
  have hclose : ∀ᶠ n in (U : Filter ℕ), A n < y n ∧ y n ≤ A n + x n := by
    filter_upwards [hx] with n hn
    have hdiv := Nat.div_add_mod (A n) (x n)
    rw [Nat.mul_comm (x n) (A n / x n)] at hdiv
    have hrem := Nat.mod_lt (A n) (show 0 < x n from hn)
    dsimp only [y]
    rw [Nat.add_mul, one_mul]
    omega
  refine ⟨y, ?_, ?_, hr⟩
  · filter_upwards [hx] with n hn
    exact (S n).nsmul_mem (Row2.leastPositive_mem hn) (A n / x n + 1)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hA (by simpa using hA.add hP.scale) ?_ ?_
    · filter_upwards [hclose] with n hn
      exact div_le_div_of_nonneg_right (by exact_mod_cast hn.1.le) (Nat.cast_nonneg n)
    · filter_upwards [hclose] with n hn
      rw [← add_div, ← Nat.cast_add]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hn.2) (Nat.cast_nonneg n)

/-- Adjacent actual periods have mean in `[r, r + h/2]` and differ by at most `h`. -/
theorem exists_adjacentPeriods (hP : StandingProfile U S P a)
    (hx : ∀ᶠ n in (U : Filter ℕ), 0 < leastPositive (S n)) {r h : ℝ}
    (ha : 0 ≤ a) (hh : a ≤ h) (hr : h < r) :
    ∃ (y z : ℕ → ℕ) (Y Z : ℝ), IsActualPeriod U S y Y ∧ IsActualPeriod U S z Z ∧
      r ≤ (Y + Z) / 2 ∧ (Y + Z) / 2 ≤ r + h / 2 ∧ Y ≤ Z ∧ Z - Y ≤ h := by
  have hh₀ := ha.trans hh
  have hr₀ := hh₀.trans_lt hr
  rcases eq_or_lt_of_le ha with ha | ha
  · subst a
    obtain ⟨y, hy⟩ := exists_period_of_zero hP hx hr₀
    exact ⟨y, y, r, r, hy, hy, by linarith, by linarith, le_rfl, by linarith⟩
  let N := ⌈2 * r / a⌉₊
  let p := N / 2
  let q := N - p
  have hN₀ : 2 * r / a ≤ (N : ℝ) := Nat.le_ceil _
  have hN₁ : (N : ℝ) < 2 * r / a + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by positivity) ha.le)
  have hN₂ : 2 ≤ N := by
    have h₂ : (2 : ℝ) ≤ 2 * r / a := (le_div_iff₀ ha).mpr (by linarith)
    exact_mod_cast h₂.trans hN₀
  have hp : 0 < p := by dsimp only [p]; omega
  have hpq : p ≤ q := by dsimp only [p, q]; omega
  have hq : 0 < q := hp.trans_le hpq
  have hqp : q ≤ p + 1 := by dsimp only [p, q]; omega
  have hpq' : (p : ℝ) ≤ q := Nat.cast_le.mpr hpq
  have hqp' : (q : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast hqp
  have hsum : (p : ℝ) + q = N := by
    exact_mod_cast (show p + q = N by dsimp only [p, q]; omega)
  have hsum' : (p : ℝ) * a + (q : ℝ) * a = (N : ℝ) * a := by rw [← add_mul, hsum]
  have hlo := (div_le_iff₀ ha).mp hN₀
  have hhi := mul_lt_mul_of_pos_right hN₁ ha
  rw [add_mul, div_mul_cancel₀ _ ha.ne', one_mul] at hhi
  have hmul (k : ℕ) (hk : 0 < k) :
      IsActualPeriod U S (fun n => k * leastPositive (S n)) ((k : ℝ) * a) := by
    have hy := leastPositive_actualPeriod hP ha
    refine ⟨hy.mem.mono fun n hn => ?_, ?_, mul_pos (Nat.cast_pos.mpr hk) ha⟩
    · simpa using (S n).nsmul_mem hn k
    · simpa only [Nat.cast_mul, mul_div_assoc] using hy.tendsto.const_mul (k : ℝ)
  refine ⟨_, _, p * a, q * a, hmul p hp, hmul q hq, ?_, ?_, ?_, ?_⟩
  · linarith only [hlo, hsum']
  · linarith only [hhi, hsum', hh]
  · exact mul_le_mul_of_nonneg_right hpq' ha.le
  · nlinarith only [mul_le_mul_of_nonneg_right hqp' ha.le, hh]

/-- The four windows of lengths `Y, Z, Z, Y` leave the prefix through `s - 4m`. -/
theorem profile_le_of_adjacentPeriods (hP : StandingProfile U S P a)
    (hx : ∀ᶠ n in (U : Filter ℕ), 0 < leastPositive (S n)) {r h s c : ℝ}
    (ha : 0 ≤ a) (hh : a ≤ h) (hr : h < r) (hbottom : 4 * (r + h / 2) ≤ s)
    (hbudget : 2 * s - 7 * r / 2 + h / 4 ≤ 1 / 2)
    (htail : 2 * s - 9 * r / 2 + h / 4 ≤ c)
    (hcap : ∀ (y : ℕ → ℕ) (Y u v : ℝ), IsActualPeriod U S y Y → 0 ≤ u → 0 ≤ v →
      2 * (u + v) ≤ 1 + Y → u + v ≤ c + 3 * Y / 2 →
      windowMass P Y u + windowMass P Y v ≤ Y / 2) :
    ∃ m, r ≤ m ∧ m ≤ r + h / 2 ∧ P s ≤ m + P (s - 4 * m) := by
  obtain ⟨y, z, Y, Z, hy, hz, hm₀, hm₁, hYZ, hdiff⟩ :=
    exists_adjacentPeriods hP hx ha hh hr
  let m := (Y + Z) / 2
  change r ≤ m at hm₀
  change m ≤ r + h / 2 at hm₁
  have hm : 2 * m = Y + Z := by dsimp only [m]; ring
  have hh₀ := ha.trans hh
  have hspan : 2 * Y + 2 * Z ≤ s := by linarith only [hbottom, hm, hm₁]
  have hb : 2 * s - 7 * m / 2 + h / 4 ≤ 1 / 2 := by linarith only [hm₀, hbudget]
  have ht : 2 * s - 9 * m / 2 + h / 4 ≤ c := by linarith only [hm₀, htail]
  have houter := hcap y Y s (s - Y - 2 * Z) hy
    (by linarith only [hspan, hy.pos, hz.pos]) (by linarith only [hspan, hy.pos])
    (by linarith only [hb, hm, hYZ, hh₀]) (by linarith only [ht, hm, hdiff])
  have hinner := hcap z Z (s - Y) (s - Y - Z) hz
    (by linarith only [hspan, hy.pos, hz.pos]) (by linarith only [hspan, hy.pos, hz.pos])
    (by linarith only [hb, hm, hdiff]) (by linarith only [ht, hm, hYZ, hh₀])
  simp only [windowMass] at houter hinner
  rw [show s - Y - 2 * Z - Y = s - 4 * m by linarith only [hm]] at houter
  rw [show s - Y - Z - Z = s - Y - 2 * Z by ring] at hinner
  exact ⟨m, hm₀, hm₁, by linarith only [houter, hinner, hm]⟩

end Erdos361.T7
