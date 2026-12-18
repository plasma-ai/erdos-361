module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.MiddleInverse
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The trimmed prefix near one third

The reflected prefix has width below four times its mass. Its Lev
interval at arity six or seven contains the omitted target.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- At step one and parameter one use seven summands. At all other
possible types six summands suffice and both lattice conditions hold. -/
private theorem third_second_arity {a b m : ℝ} {d j : ℕ}
    (ha' : a ≤ 1 / 10) (hb : b < 7 / 20 - a)
    (hm : 11 / 120 - a / 2 ≤ m) (hinv : 4 * m ≤ b)
    (hd : 1 ≤ d) (hj : 1 ≤ j) (hpack : (d : ℝ) * j * m ≤ b - a) :
    ∃ k : ℕ, 2 * j ≤ k ∧ d ∣ 60 ∧ d ∣ k ∧
      (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * m < 1 ∧
      1 < (k : ℝ) * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * m := by
  have hdj : d * j ≤ 3 := by
    by_contra! h
    have h₄ : (4 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast (show 4 ≤ d * j by omega)
    linarith [mul_le_mul_of_nonneg_right h₄ (show 0 ≤ m by linarith)]
  have hd₃ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₃ := (Nat.le_mul_of_pos_left j hd).trans hdj
  have htypes : d = 1 ∧ j = 1 ∨ d = 1 ∧ j = 2 ∨ d = 1 ∧ j = 3 ∨
      d = 2 ∧ j = 1 ∨ d = 3 ∧ j = 1 := by
    interval_cases d <;> interval_cases j <;> omega
  rcases htypes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨7, by decide, by decide, by decide, ?_, ?_⟩ <;> norm_num at hpack ⊢ <;> linarith
  all_goals
    refine ⟨6, by decide, by decide, by decide, ?_, ?_⟩ <;> norm_num at hpack ⊢ <;> linarith

/-- A prefix retaining the mass supplied by the two reflections
cannot have minimum scale in the remaining range. -/
theorem third_second {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hc : 13 / 40 < c) (hch : c ≤ 1 / 3) (ha : 1 / 20 ≤ a) (ha' : a ≤ 1 / 10)
    (hm : 11 / 120 - a / 2 ≤ P (1 - a - 2 * c)) : False := by
  have ht : 0 ≤ 1 - a - 2 * c := by linarith
  have hpos : 0 < P (1 - a - 2 * c) := by linarith
  obtain ⟨d, j, ρ, _, b, hd, hj, hab, hbt, heq, hpack, _, _, _, hfill⟩ :=
    T3.prefixLevBlock hP ht hpos
  have hb : 0 ≤ b := by linarith
  have hthreshold := middleThreshold_inverse (d := 60) (q := 4) (by decide)
    (fun i hi hil => by interval_cases i <;> decide) hb (by norm_num; linarith)
  have hbound := Shared.profileLeOfThreshold (U : Filter ℕ) S P 60 b _
    hP.toIsProfile hb ((hS.mono fun _ hn => hn.1).and hP.omits) hthreshold
  rw [heq] at hbound
  obtain ⟨k, hk, h60, hdk, hlo, hhi⟩ :=
    third_second_arity ha' (by linarith) hm (by norm_num at hbound; linarith) hd hj hpack
  obtain ⟨n, hmem, hn, hns⟩ := ((hfill k hk 1 1 hlo hhi).and (hS.and hP.omits)).exists
  have hres : (n : ZMod d) = k * ρ := by
    rw [(ZMod.natCast_eq_zero_iff n d).mpr (h60.trans hn.1),
      (ZMod.natCast_eq_zero_iff k d).mpr hdk, zero_mul]
  exact hns (hmem n hres (by simp) (by simp))

end Erdos361.Reciprocal
