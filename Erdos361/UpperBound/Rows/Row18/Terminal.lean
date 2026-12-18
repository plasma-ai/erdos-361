module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 18 on `[5/12, 4/9]` at large minima below three eighths

On multiples of
210 with `s ∈ [5/12, 4/9]` and a least positive member of scale `E = (9s - 2)/14 ≤ a ≤ 3s/8`,
suppose `P(s) > s/4`. The actual period `2x` and the cutoff `t = (1 + 2a)/3` meet the pure
triple, so `P(t) - P(t - 2a) ≤ 2a/3`, and likewise at `s` when `s < t`.

- For `a ≤ 1/7` the donor through `t - 2a` (when `t ≤ s`) or `s - 2a` (when `s < t`) has more
  than half its host width, so its step and Lev parameter are one, and its sevenfold Lev interval
  contains the target (`two_mul_profile_le`).
- For `a ≥ 1/7` the profile vanishes at `t - 2a ≤ a`, so `P(s) ≤ 2a/3 + max(0, s - t) ≤ s/4`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row18

open Shared

/-- **A prefix of Lev type `(1,1)` reaches the target.** A standing profile and a cutoff `c ≥ a`
with `6a + c ≤ 1` and `7a + 7P(c) > 1` have `2P(c) ≤ c - a`. Otherwise the prefix through `c`
has width below `2P(c)`, so its step and Lev parameter are one, and its sevenfold Lev interval
starts below the target and ends above it. -/
theorem two_mul_profile_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a c : ℝ}
    (hP : StandingProfile U S P a) (hac : a ≤ c) (h1 : 6 * a + c ≤ 1)
    (h7 : 1 < 7 * a + 7 * P c) : 2 * P c ≤ c - a := by
  by_contra! hw
  have ha0 : 0 ≤ a := ge_of_tendsto hP.scale (Eventually.of_forall fun n => by positivity)
  have hm : 0 < P c := by linarith
  obtain ⟨d, j, ρ, b, hd, hj, hab, hbc, hwLo, hhit⟩ := T3.prefixLev hP (by linarith) hm
  have hdj : d * j < 2 := by
    by_contra! h
    have h' : (2 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' hm.le]
  have hd1 : d ≤ 1 := (Nat.le_mul_of_pos_right d hj).trans (by omega)
  have hj1 : j ≤ 1 := (Nat.le_mul_of_pos_left j hd).trans (by omega)
  interval_cases d
  interval_cases j
  norm_num at hwLo
  rcases hhit 7 (by norm_num) (Eventually.of_forall fun _ => Subsingleton.elim _ _) with h | h <;>
    norm_num at h <;> linarith

/-- **Row 18 at large minima below three eighths.** On multiples of 210 with `s ∈ [5/12, 4/9]`,
a standing profile of scale `(9s - 2)/14 ≤ a ≤ 3s/8` has `P(s) ≤ s/4`. -/
theorem profile_le_pure {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (hlo : 5 / 12 ≤ s)
    (hhi : s ≤ 4 / 9) (has : (9 * s - 2) / 14 ≤ a) (has' : a ≤ 3 * s / 8) : P s ≤ s / 4 := by
  by_contra! hR
  have ha : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP ha
  -- The actual period `2x` and its pure triple.
  have h2x : IsActualPeriod U S (fun n => 2 * leastPositive (S n)) (2 * a) := by
    refine ⟨hx.mem.mono fun n hn => ?_, ?_, by linarith⟩
    · show 2 * leastPositive (S n) ∈ S n
      rw [two_mul]
      exact (S n).add_mem hn hn
    · simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hx.tendsto.const_mul 2
  have hpure (t : ℝ) (h₁ : 2 * a ≤ t) (h₂ : 3 * t ≤ 1 + 2 * a)
      (h₃ : 2 * a ≤ 6 * (1 - 4 * t + 3 * (2 * a))) : P t - P (t - 2 * a) ≤ 2 * a / 3 :=
    T3.pureTriple (by norm_num : 10 ∣ 210) U S P a _ (2 * a) t hP h210 h2x h₁ h₂ h₃
  have hzero (z : ℝ) (hz : z ≤ a) : P z = 0 :=
    profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale z hz
  have ht := hpure ((1 + 2 * a) / 3) (by linarith) (by linarith) (by linarith)
  rcases le_or_gt a (1 / 7) with h7 | h7
  · rcases le_or_gt ((1 + 2 * a) / 3) s with hts | hts
    · -- The donor through `t - 2a` has more than half its host width `(1 - 7a)/3`.
      have hst := profile_sub_le hP.toIsProfile hts
      have hlev := two_mul_profile_le hP (c := (1 + 2 * a) / 3 - 2 * a) (by linarith)
        (by linarith) (by linarith)
      linarith
    · -- The donor through `s - 2a` has more than half its host width `s - 3a`.
      have hs := hpure s (by linarith) (by linarith) (by linarith)
      rcases le_or_gt a (s - 2 * a) with hc | hc
      · have hlev := two_mul_profile_le hP (c := s - 2 * a) hc (by linarith) (by linarith)
        linarith
      · rw [hzero (s - 2 * a) hc.le] at hs
        linarith
  · -- The donor through `t - 2a ≤ a` is empty.
    rw [hzero ((1 + 2 * a) / 3 - 2 * a) (by linarith)] at ht
    rcases le_or_gt ((1 + 2 * a) / 3) s with hts | hts
    · have hst := profile_sub_le hP.toIsProfile hts
      linarith
    · have hst := profile_monotone hP.toIsProfile hts.le
      linarith

end Erdos361.Row18
