module

public import Erdos361.Exact.NinthsData
import Erdos361.Exact.NinthsParity
import Erdos361.Exact.NinthsPureHigh
import Erdos361.UpperBound.Anchors.A6.Generator
import Erdos361.UpperBound.Rows.Row1.TwoWindows
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Rows.T3.Shell
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Pure triples at four ninths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- A prefix of width `(1 - 7a)/3` occupying at least half its sites
must fill one parity. In step one, seven sums reach the omitted target. -/
private theorem ninths_pure_line (D : NinthsData U S P a) (ha : a < 1 / 7)
    {c : ℝ} (hc : c = (1 - 4 * a) / 3) (hm : c - a ≤ 2 * P c) :
    ∀ t, a ≤ t → t ≤ c → P t = (t - a) / 2 := by
  have hP := D.hP
  have hp : 0 < P c := by linarith
  obtain ⟨d, j, ρ, y, b, hd, hj, hab, hbc, -, hspan, -, -, hev, hfill⟩ :=
    T3.prefixLevBlock hP (by linarith) hp
  have hdj : d * j ≤ 2 := by
    by_contra! h
    have h' : (3 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h' hp.le]
  have hd2 := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj2 := (Nat.le_mul_of_pos_left j hd).trans hdj
  have hd' : d = 2 := by
    by_contra hn
    obtain rfl : d = 1 := by omega
    have hhit := hfill 7 (by omega) 1 1
      (by interval_cases j <;> norm_num at hspan ⊢ <;> linarith)
      (by interval_cases j <;> norm_num at hspan ⊢ <;> linarith)
    obtain ⟨n, hnS, hmiss⟩ := (hhit.and hP.omits).exists
    exact hmiss (hnS n (Subsingleton.elim _ _) (by simp) (by simp))
  subst d
  have half (u v : ℝ) (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ c) :
      2 * (P v - P u) ≤ v - u := by
    have hs := T3.mul_shell_le_of_class hP (D.ha.trans hu) huv (fun _ => ρ) (by
      filter_upwards [hev] with n hn
      obtain ⟨-, hx, hstep, -, hI⟩ := hn
      intro z hz hz₁ hz₂
      exact A6.natCast_eq_of_differenceStep hstep hx hI hz ((Nat.zero_le _).trans_lt hz₁)
        (hz₂.trans (Nat.floor_le_floor (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg n)))))
    simpa using hs
  intro t hat htc
  have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  linarith [half a t le_rfl hat htc, half t c hat htc le_rfl]

/-- The pure triple with twice the minimum rules out all minima in
`[2/15, 1/6)`. Below one seventh reflection forces half density on
the initial interval. At and above one seventh the terminal interval is full. -/
theorem ninths_pure (D : NinthsData U S P a) (hc : NinthsCap U S P)
    (ha : 2 / 15 ≤ a) (hu : a < 1 / 6) : False := by
  have hP := D.hP
  have ha₀ : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP ha₀
  have hy := Row1.isActualPeriod_two_mul hx.mem hx.tendsto ha₀
  set t := (1 + 2 * a) / 3 with ht
  have hp : P t - P (t - 2 * a) ≤ 2 * a / 3 :=
    T3.pureTriple (by norm_num : 10 ∣ 210) U S P a _ _ t hP (D.hS.mono fun _ h => h.1)
      hy (by linarith) (by linarith) (by linarith)
  rw [show t - 2 * a = (1 - 4 * a) / 3 by linarith] at hp
  rcases lt_or_ge a (1 / 7) with h7 | h7
  · have href := reflectedShell_minimum hP ha₀ 1 (t := t) (s := 4 / 9)
      (by linarith) (by linarith)
    push_cast at href
    rw [D.hm, max_eq_right (by linarith)] at href
    have hline := ninths_pure_line D h7 rfl (by linarith)
    exact ninths_parity D ha h7 hline (by linarith [hline _ (by linarith) le_rfl])
  · have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale ((1 - 4 * a) / 3)
      (by linarith)
    exact ninths_pure_high D hc h7 hu (by linarith)

end Erdos361.Reciprocal
