module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A6.Generator
import Erdos361.UpperBound.Anchors.A6.Mixed
import Erdos361.UpperBound.Anchors.A6.Sixfold
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # Anchor A6 on `143/1127 ≤ a ≤ 17/133`

On multiples of 420, suppose `P(10/23) > 3/28`. The short donor through `c = 10/23 - 2a` has
mass `p > p₀ = 1/7 - a` (`lt_donor_large`), and here `2c < 3a` and `6c < 1 + a`.

- The sixfold bound (`sixfold_le`) gives `4p ≤ c - a < 4p₀` or
  `min(3p, p + (b - a)/d) ≤ a/3`. Since `3p₀ > a/3`, the donor has `p + (b - a)/d ≤ a/3`, so
  its Lev parameter `j` has `(j + 1) p ≤ a/3 < 3p` and `j = 1`.
- The generator `x + y` of scale `a + b ≤ 9/28` gives `a + b < K = 7/23`
  (`generatorGap_large`).
- A step `d ≥ 2` has `2p ≤ b - a`, so `b ≥ K/2`, and doubling `y` gives `b > 9/56`. The band
  left by the generator gap gives `2p ≤ K - a - 9/56 + (K/2 - 9/28 + b)₊ < 2p₀`.
- Step one has `p ≤ b - a ≤ 2p`, and the sevenfold interval runs from below
  `7a + (b - a) < 5a + K < 1` to above `7(a + p) > 1`, so it holds the target. -/

@[expose] public section

open Filter Topology

namespace Erdos361.A6

open Shared

/-- **A6 on `143/1127 ≤ a ≤ 17/133`.** On multiples of 420 with `143/1127 ≤ a ≤ 17/133`,
`P(10/23) ≤ 3/28`. -/
theorem terminal_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 143 / 1127 ≤ a)
    (ha' : a ≤ 17 / 133) : P (10 / 23) ≤ 3 / 28 := by
  classical
  by_contra! hm
  have hp := lt_donor_large hP h420 (by linarith) ha' hm
  have hgap (z : ℕ → ℕ) (Y : ℝ) (hz : ∀ᶠ n in U, z n ∈ S n)
      (hzY : Tendsto (fun n => (z n : ℝ) / n) U (𝓝 Y)) (h₁ : 7 / 23 ≤ Y) (h₂ : Y ≤ 9 / 28) :
      False :=
    generatorGap_large hP h420 (by linarith) ha' hm hz hzY h₁ (by linarith) h₂
  -- The Lev block of the short donor.
  obtain ⟨d, j, ρ, y, b, hd, hj, -, hbc, hPb, hlo, hhi, hb, hw, hev, hfill⟩ :=
    T3.prefixLevBlock_mem hP (c := 10 / 23 - 2 * a) (by linarith) (by linarith)
  have hy : ∀ᶠ n in U, y n ∈ S n := hev.mono fun n hn => (mem_prefixMembers.mp hn.1).2
  have hp0 : 0 ≤ P (10 / 23 - 2 * a) := by linarith
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  -- The sixfold bound leaves `p + (b - a)/d ≤ a/3`.
  have hsix : P (10 / 23 - 2 * a) + (b - a) / d ≤ a / 3 := by
    rcases sixfold_le hP h420 (by linarith) (by linarith) hbc (by linarith) (by linarith)
      (by linarith) hd hw (hev.mono fun n hn => ⟨hn.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2⟩) with
      h | h
    · linarith
    · rcases min_cases (3 * P (10 / 23 - 2 * a)) (P (10 / 23 - 2 * a) + (b - a) / d) with
        ⟨hmn, -⟩ | ⟨hmn, -⟩ <;> rw [hmn] at h <;> linarith
  -- The Lev parameter is one, since `j p ≤ (b - a)/d ≤ a/3 - p < 2p`.
  have hj1 : j = 1 := by
    by_contra hj1
    have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
    have h₁ : (j : ℝ) * P (10 / 23 - 2 * a) ≤ (b - a) / d := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have h₂ := mul_le_mul_of_nonneg_right hj2 hp0
    linarith
  subst hj1
  push_cast at hlo hhi
  -- The generator `x + y` puts the donor top below `7/23 - a`.
  have hbK : a + b < 7 / 23 := by
    by_contra! h
    exact hgap (fun n => leastPositive (S n) + y n) (a + b)
      (((leastPositive_actualPeriod hP (by linarith)).mem.and hy).mono fun n hn =>
        (S n).add_mem hn.1 hn.2)
      ((hP.scale.add hb).congr fun n => by push_cast; ring) h (by linarith)
  rcases hd.eq_or_lt with hd1 | hd2
  · -- Step one: the sevenfold interval holds the target.
    subst hd1
    have h := T3.word_le (m := fun _ => 0) (M := 0) hP (hfill 7 (by norm_num))
      (Eventually.of_forall fun n => ⟨(S n).zero_mem, Subsingleton.elim _ _⟩) (by simp) one_pos
    push_cast at h hlo hhi
    rcases h with h | h <;> linarith
  · -- A larger step: the doubled and translated gaps leave too little width.
    have hd2' : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d from hd2)
    have h₂ := mul_le_mul_of_nonneg_right hd2' hp0
    rcases lt_or_ge b (7 / 23 / 2) with hbK2 | hbK2
    · linarith
    have hbG : 9 / 28 / 2 ≤ b := by
      by_contra! h
      exact hgap (fun n => y n + y n) (2 * b) (hy.mono fun n hn => (S n).add_mem hn hn)
        ((hb.const_mul 2).congr fun n => by push_cast; ring) (by linarith) (by linarith)
    have hcls : ∀ᶠ n in U, ∀ z ∈ S n, 0 < z → z ≤ ⌊(10 / 23 - 2 * a) * n⌋₊ →
        (z : ZMod d) = ρ :=
      hev.mono fun n hn z hz hz0 hzc => natCast_eq_of_differenceStep hn.2.2.1 hn.2.1
        hn.2.2.2.2 hz hz0 hzc
    have hband := mul_profile_le_of_generatorGap hP hgap (by norm_num) (by norm_num) hy hb hbG
      hbc (by linarith) hPb hcls
    rcases max_cases 0 (7 / 23 / 2 - 9 / 28 + b) with ⟨hmx, -⟩ | ⟨hmx, -⟩ <;>
      rw [hmx] at hband <;> linarith

end Erdos361.A6
