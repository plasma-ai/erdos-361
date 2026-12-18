module

public import Erdos361.Exact.OuterExact
public import Erdos361.UpperBound.Shared.Profile
public import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-!
# A common threshold for the outer ranges

For fixed c the eligible least nondivisors form a finite set. The
remaining targets are precisely the multiples of one explicit integer.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The modulus of the targets outside the strict outer ranges. -/
noncomputable def outerModulus (c : ℝ) : ℕ :=
  (Finset.Icc 1 ⌈1 / min c (1 - c)⌉₊).lcm id

/-- Use the reflected prefix above half and the original prefix otherwise. -/
noncomputable def outerValue (c : ℝ) (n : ℕ) : ℕ :=
  let M := ⌊c * n⌋₊
  let N := n - M - 1
  let q := leastNondivisor n
  if c ≤ 1 / 2 then M / q + q - 2
  else n / 2 - N + N / q

private theorem outer_ceil {q : ℕ} {s : ℝ} (hq : 2 ≤ q) (hs : 0 < s) :
    q ≤ ⌈1 / s⌉₊ ↔ ((q : ℝ) - 1) * s < 1 := by
  have h := Nat.add_one_le_ceil_iff (n := q - 1) (a := 1 / s)
  rwa [Nat.sub_add_cancel (show 1 ≤ q by omega), Nat.cast_sub (show 1 ≤ q by omega),
    Nat.cast_one, lt_div_iff₀ hs] at h

theorem outer_modulus_iff {c : ℝ} {n : ℕ} (hc : 0 < c) (hc' : c < 1) (hn : 0 < n) :
    ¬ outerModulus c ∣ n ↔ ((leastNondivisor n : ℝ) - 1) * min c (1 - c) < 1 := by
  have hq := two_le_leastNondivisor n
  rw [← outer_ceil hq (lt_min hc (sub_pos.mpr hc')), outerModulus, Finset.lcm_dvd_iff]
  constructor
  · intro h
    by_contra! hl
    apply h
    intro d hd
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hd
    exact dvd_of_lt_leastNondivisor hlo (hhi.trans_lt hl)
  · intro hl h
    exact leastNondivisor_not_dvd hn (h (leastNondivisor n) (Finset.mem_Icc.mpr ⟨by omega, hl⟩))

/-- A single threshold works for all targets outside the excluded progression. -/
theorem outer_real_exact {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ n in atTop, ¬ outerModulus c ∣ n → maximumSizeReal c n = outerValue c n := by
  let M (n : ℕ) := ⌊c * n⌋₊
  have hM : Tendsto (fun n : ℕ => (M n : ℝ) / n) atTop (𝓝 c) :=
    Shared.tendsto_div_of_abs_sub_le le_rfl
      (Eventually.of_forall (Shared.abs_floor_sub_le hc.le))
  have hs := lt_min hc (sub_pos.mpr hc')
  have hall : ∀ᶠ n in atTop, ∀ q ∈ Finset.Icc 2 ⌈1 / min c (1 - c)⌉₊,
      q = leastNondivisor n → maximumSizeReal c n = outerValue c n := by
    rw [eventually_all_finset]
    intro q hq
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hq
    have h := (outer_ceil hlo hs).mp hhi
    by_cases hl : c ≤ 1 / 2
    · rw [min_eq_left (by linarith : c ≤ 1 - c)] at h
      filter_upwards [outer_left hlo hc h hM] with n hn
      intro he
      simp only [outerValue, hl, ite_true, ← he]
      exact hn he
    · rw [min_eq_right (by linarith : 1 - c ≤ c)] at h
      filter_upwards [outer_right hlo (lt_of_not_ge hl) hc' h hM] with n hn
      intro he
      simp only [outerValue, hl, ite_false, ← he]
      exact hn he
  filter_upwards [hall, eventually_gt_atTop 0] with n hall hn
  intro h
  have hq := two_le_leastNondivisor n
  have hhi := (outer_ceil hq hs).mpr ((outer_modulus_iff hc hc' hn).mp h)
  exact hall _ (Finset.mem_Icc.mpr ⟨hq, hhi⟩) rfl

end Erdos361.Reciprocal
