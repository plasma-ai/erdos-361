module

public import Erdos361.UpperBound.Shared.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The lattice of an extremal positive prefix

At equality in the packing bound, the limiting Lev interval fills the
whole span at each arity at least two. A nontrivial difference step
would place the omitted target inside one of these intervals.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- At a reciprocal cutoff, a full progression has limiting minimum at least `1 / (k + 1)`. -/
theorem positive_lattice {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {k d j : ℕ} {ρ : ZMod d} (hP : StandingProfile U S P a) (hk : 2 ≤ k)
    (hdiv : ∀ᶠ n : ℕ in U, ∀ h : ℕ, 0 < h → h ≤ k → h ∣ n)
    (ha : 0 < a) (hd : 1 ≤ d) (hj : 1 ≤ j)
    (hpack : d * j * (1 / ((k : ℝ) * (k + 1))) ≤ 1 / (k : ℝ) - a)
    (heq : d * (1 / ((k : ℝ) * (k + 1))) = 1 / (k : ℝ) - a)
    (hfill : ∀ m : ℕ, 2 * j ≤ m → ∀ lo hi : ℝ,
      (m : ℝ) * a + 2 * j * (1 / (k : ℝ) - a) -
          j * (j + 1) * d * (1 / ((k : ℝ) * (k + 1))) < lo →
      hi < (m : ℝ) * a + (m - 2 * j) * (1 / (k : ℝ) - a) +
          j * (j + 1) * d * (1 / ((k : ℝ) * (k + 1))) →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod d) = m * ρ → lo * n ≤ z → (z : ℝ) ≤ hi * n → z ∈ S n) :
    1 / ((k : ℝ) + 1) ≤ a := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hscale : (k : ℝ) * (k + 1) * a = k + 1 - d := by
    field_simp at heq
    linarith
  have hdk : d ≤ k := by
    have h : (d : ℝ) < k + 1 := by linarith [show 0 < (k : ℝ) * (k + 1) * a by positivity]
    exact Nat.le_of_lt_succ (by exact_mod_cast h)
  have hj1 : j = 1 := by
    rw [← heq] at hpack
    have h := le_of_mul_le_mul_right hpack (by positivity)
    have h' := le_of_mul_le_mul_left (show (d : ℝ) * j ≤ d * 1 by simpa using h) hd0
    exact le_antisymm (by exact_mod_cast h') hj
  subst j
  by_cases hd1 : d = 1
  · subst d
    rw [div_le_iff₀ (by positivity)]
    simp only [Nat.cast_one] at hscale
    exact le_of_mul_le_mul_left (by linarith) hk0
  -- The first multiple of d above k has the same residue as the target.
  let m := d * (k / d + 1)
  have hm : k < m := Nat.lt_mul_div_succ k hd
  have hmk : m ≤ k + d := by
    rw [show m = d * (k / d) + d by simp [m, Nat.mul_add]]
    exact Nat.add_le_add_right (Nat.mul_div_le k d) d
  have hma : (m : ℝ) * a < 1 := by
    have hlt : ((k : ℝ) + d) * a < 1 := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ (k : ℝ) * (k + 1) by positivity)
      have hgt : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
      linarith [congrArg (fun z : ℝ => ((k : ℝ) + d) * z) hscale, mul_pos hd0 (sub_pos.mpr hgt)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hmk) ha.le) hlt
  have hmb : 1 < (m : ℝ) * (1 / k) := by
    rw [← mul_div_assoc, mul_one, lt_div_iff₀ hk0, one_mul]
    exact_mod_cast hm
  have hhit := hfill m (by omega) 1 1 (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨n, hn, hmiss, hmul⟩ := (hhit.and (hP.omits.and hdiv)).exists
  exact (hmiss (hn n (by
    rw [(ZMod.natCast_eq_zero_iff n d).mpr (hmul d hd hdk),
      (ZMod.natCast_eq_zero_iff m d).mpr (dvd_mul_right _ _), zero_mul]) (by simp) (by simp))).elim

end Erdos361.Reciprocal
