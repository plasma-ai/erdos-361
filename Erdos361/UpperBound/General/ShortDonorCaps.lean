module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The short-donor caps

In the four-window range `4 a ≤ s ≤ 5 a`, the short donor below `t₃ = s - 3 a` has mass
`p = P(t₃)` and span limit `w ≤ W = s - 4 a`. The limiting Lev block gives a difference step `d`
and a Lev parameter `j` with `d j p ≤ w ≤ d (j + 1) p`. If `d j ≥ 4` then `p ≤ W/4`. The other
five types fill blocks of the target's class at arities 8, 9 and 10, and a block straddling `n`
would put `n` in `S_n`. The resulting inequalities on `w` and `p` cap `p` linearly. -/

@[expose] public section

open Filter Topology

namespace Erdos361

open Shared

/-- The short-donor inequalities at cutoff `s`, benchmark `B` and least scale `a`, with
`W = s - 4 a`: the arity-9 lower endpoints stay below the target, the arity-10 upper endpoints
pass it, and the five linear caps are at most `W/4`. -/
def ShortDonorGates (s B a : ℝ) : Prop :=
  4 * a ≤ s ∧ 9 * a + 3 * (s - 4 * a) < 1 ∧
    1 ≤ 10 * a + 10 * (B - a) ∧ 1 ≤ 10 * a + 18 * (B - a) ∧ 1 ≤ 10 * a + 24 * (B - a) ∧
    1 ≤ 10 * a + 20 * (B - a) ∧
    (26 * a - 5 / 2) / 9 ≤ (s - 4 * a) / 4 ∧ (14 * a - 1) / 54 ≤ (s - 4 * a) / 4 ∧
    (1 - 8 * a) / 36 ≤ (s - 4 * a) / 4 ∧ (22 * a - 2) / 16 ≤ (s - 4 * a) / 4 ∧
    (1 - 9 * a) / 27 ≤ (s - 4 * a) / 4

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- A block of the target's class whose endpoint scales straddle `1` would put the target in
its submonoid, so either the lower scale is at least `1` or the upper scale at most `1`. -/
theorem one_le_or_le_one_of_block (hP : StandingProfile U S P a) {d : ℕ} {c : ZMod d}
    (hres : ∀ᶠ n : ℕ in U, (n : ZMod d) = c) {A Z : ℕ → ℝ} {α ζ : ℝ}
    (hA : Tendsto (fun n => A n / n) U (𝓝 α)) (hZ : Tendsto (fun n => Z n / n) U (𝓝 ζ))
    (hfill : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = c → A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n) :
    1 ≤ α ∨ ζ ≤ 1 := by
  by_contra! h
  have hhit := strictStraddle U S d A Z α ζ hP.le_atTop hA hZ h.1 h.2 (by
    filter_upwards [hfill, hres] with n hn hc z hAz hzZ hz
    exact hn z (hz.trans hc) hAz hzZ)
  obtain ⟨n, hn, hn'⟩ := (hhit.and hP.omits).exists
  exact hn' hn

/-- On even targets divisible by three, if the short donor mass exceeds `B - a` with `a ≤ B`,
the gates give `P(t₃) ≤ (s - 4 a)/4`. -/
theorem shortDonor_le_of_gates (hP : StandingProfile U S P a) (heven : ∀ᶠ n in U, 2 ∣ n)
    (hthree : ∀ᶠ n in U, 3 ∣ n) (ha : 0 < a) {s B : ℝ} (hgates : ShortDonorGates s B a)
    (haB : a ≤ B) (hp : B - a < P (s - 3 * a)) : P (s - 3 * a) ≤ (s - 4 * a) / 4 := by
  obtain ⟨hs4, hF8, hZ₁, hZ₂, hZ₃, hZ₄, hc₁, hc₂, hc₃, hc₄, hc₅⟩ := hgates
  set p := P (s - 3 * a)
  have hp0 : 0 < p := by linarith
  obtain ⟨w, d, j, ρ, hw0, hwt, hd, hj, hlow, hup, hρ, hblock⟩ :=
    shortDonor_levBlock hP (by linarith) hp0
  have hwW : w ≤ s - 4 * a := by linarith
  -- Large types are capped by the span directly.
  by_cases hdj : 4 ≤ d * j
  · have : (4 : ℝ) ≤ d * j := by exact_mod_cast hdj
    nlinarith
  have hd3 : d ≤ 3 := le_trans (Nat.le_mul_of_pos_right d hj) (by omega)
  have hj3 : j ≤ 3 := le_trans (Nat.le_mul_of_pos_left j hd) (by omega)
  have hn2 : ∀ᶠ n : ℕ in U, (n : ZMod 2) = 0 :=
    heven.mono fun n hn => (ZMod.natCast_eq_zero_iff n 2).mpr hn
  have hn3 : ∀ᶠ n : ℕ in U, (n : ZMod 3) = 0 :=
    hthree.mono fun n hn => (ZMod.natCast_eq_zero_iff n 3).mpr hn
  -- The block at arity `h`, with the target in its class.
  have hstr (h : ℕ) (hh : 2 * j ≤ h) (hres : ∀ᶠ n : ℕ in U, (n : ZMod d) = h * ρ) :
      1 ≤ h * a + 2 * j * w - j * (j + 1) * d * p ∨
        h * a + (h - 2 * j) * w + j * (j + 1) * d * p ≤ 1 := by
    obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock h hh
    exact one_le_or_le_one_of_block hP hres hA hZ hfill
  interval_cases d <;> interval_cases j <;> try omega
  · -- `(d, j) = (1, 1)`.
    have h9 := hstr 9 (by norm_num) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    have h10 := hstr 10 (by norm_num) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    norm_num at hlow hup h9 h10
    rcases h9 with h9 | h9 <;> rcases h10 with h10 | h10 <;> linarith
  · -- `(d, j) = (1, 2)`.
    have h9 := hstr 9 (by norm_num) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    have h10 := hstr 10 (by norm_num) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    norm_num at hlow hup h9 h10
    rcases h9 with h9 | h9 <;> rcases h10 with h10 | h10 <;> linarith
  · -- `(d, j) = (1, 3)`.
    have h9 := hstr 9 (by norm_num) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    have h10 := hstr 10 (by norm_num) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    norm_num at hlow hup h9 h10
    rcases h9 with h9 | h9 <;> rcases h10 with h10 | h10 <;> linarith
  · -- `(d, j) = (2, 1)`: even arities reach the even target.
    have h8 := hstr 8 (by norm_num) (hn2.mono fun n hn => by
      rw [hn, show ((8 : ℕ) : ZMod 2) = 0 by decide, zero_mul])
    have h10 := hstr 10 (by norm_num) (hn2.mono fun n hn => by
      rw [hn, show ((10 : ℕ) : ZMod 2) = 0 by decide, zero_mul])
    norm_num at hlow hup h8 h10
    rcases h8 with h8 | h8 <;> rcases h10 with h10 | h10 <;> linarith
  · -- `(d, j) = (3, 1)`: arity nine reaches the target divisible by three.
    have h9 := hstr 9 (by norm_num) (hn3.mono fun n hn => by
      rw [hn, show ((9 : ℕ) : ZMod 3) = 0 by decide, zero_mul])
    norm_num at hlow hup h9
    rcases h9 with h9 | h9 <;> linarith

end Erdos361
