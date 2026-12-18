module

public import Erdos361.Exact.NinthsLowData
import Erdos361.Exact.NinthsEvenTerminal
import Erdos361.UpperBound.Anchors.A6.Generator
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Rows.T3.Shell
import Mathlib.Tactic.Linarith

/-! # The even steps with Lev parameter one at four ninths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Step four forces density one quarter throughout the prefix. A member near
`a + 11r/4`, where `r = 1/9 - a`, reflects the terminal interval into itself
up to a margin smaller than the excess over half its width. -/
private theorem ninths_four_one {b : ℝ} {ρ : ZMod 4} {y : ℕ → ℕ}
    (D : NinthsData U S P a) (hu : a < 1 / 9) (hp : 1 / 9 - a ≤ P (4 / 9 - 3 * a))
    (L : NinthsLev U S P a b 4 1 ρ y)
    (hsh : 1 / 9 - a ≤ P (4 / 9) - P ((1 + 7 * a) / 4)) : False := by
  have hclass (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 4 / 9 - 3 * a) :
      4 * (P v - P u) ≤ v - u := by
    have h := T3.mul_shell_le_of_class D.hP hu huv (fun _ => ρ) (by
      filter_upwards [L.hev] with n hn
      intro z hz hz₁ hz₂
      exact A6.natCast_eq_of_differenceStep hn.2.2.1 hn.2.1 hn.2.2.2.2 hz
        ((Nat.zero_le _).trans_lt hz₁)
        (hz₂.trans (Nat.floor_le_floor (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg n)))))
    simpa using h
  set r := 1 / 9 - a with hr
  have ha := D.ha
  have hzero := profileZeroBelowScale (U : Filter ℕ) S P a D.hP.toIsProfile D.hP.scale a le_rfl
  have hband : P (a + 8 * r / 3) < P (a + 17 * r / 6) := by
    have h₁ := hclass a (a + 8 * r / 3) ha (by linarith) (by linarith)
    have h₂ := hclass (a + 17 * r / 6) (4 / 9 - 3 * a) (by linarith) (by linarith) le_rfl
    linarith
  obtain ⟨z, Y, hYl, hYr, hz, hY⟩ :=
    T3.exists_member_of_lt D.hP (by linarith) (by linarith) hband
  have hrefl := T3.shell_le_of_reflect_mem D.hP hz hY (s := 4 / 9)
    (δ := 4 / 9 - (1 + 7 * a) / 4) (by linarith) (by linarith)
  rw [sub_sub_cancel] at hrefl
  exact (not_lt_of_ge hsh) (hrefl.trans_lt (max_lt (by linarith) (by linarith)))

/-- Neither even step with Lev parameter one is possible through `4/9 - 3a`. -/
theorem ninths_even {b : ℝ} {d : ℕ} {ρ : ZMod d} {y : ℕ → ℕ}
    (D : NinthsData U S P a) (hc : NinthsCap U S P) (ha : 2 / 21 ≤ a) (hu : a < 1 / 9)
    (hp : 1 / 9 - a ≤ P (4 / 9 - 3 * a)) (L : NinthsLev U S P a b d 1 ρ y)
    (hd : d = 2 ∨ d = 4) : False := by
  have hsh := ninths_terminal_count D hc ha hu
  rcases hd with rfl | rfl
  · -- The fivefold interval covers the reflected terminal interval in one parity.
    have hbc := L.hbc
    have hw := L.hwLo
    push_cast at hw
    have h := ninths_even_terminal (k := 5) (ρ := ρ) (m := fun _ => 0) (M := 0) D hu
      (L.hfill 5 (by decide)) (Eventually.of_forall fun n => (S n).zero_mem)
      (by simp) (by norm_num) hsh (by push_cast; linarith)
    push_cast at h
    linarith
  · exact ninths_four_one D hu hp L hsh

end Erdos361.Reciprocal
