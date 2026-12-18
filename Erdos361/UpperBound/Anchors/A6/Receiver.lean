module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A6.Generator
import Erdos361.UpperBound.Anchors.A6.Mixed
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Anchor A6 on `5/42 ≤ a ≤ 143/1127`

On multiples of 420, suppose `P(10/23) > 3/28`. The short donor through `c = 10/23 - 2a` has
mass `p > r = 1/7 - a` (`lt_donor_large`), and its top `b` has `a + b < K`, where
`K = max(7/23, 3(10/23 - a - 3/28)/2)`, since `x + y` is a member of scale `a + b ≤ 9/28`
(`generatorGap_large`). Its Lev type `(d, j)` has `d j p ≤ b - a < K - 2a < 4p`, so `d j ≤ 3`.

- `(1, j)`: the sevenfold interval runs from below `7a + 2j(K - 2a) - j(j + 1) r ≤ 1` to above
  `7(a + p) > 1`, so it holds the target.
- `(3, 1)`: the sixfold interval runs from below `4a + K < 1` to above `6a + 18p > 1`.
- `(2, 1)`: the sixfold interval starts below `1`, so it ends at most at `1`, which gives
  `6a + 4(b - a) + 4p ≤ 1`. If `b < K/2`, then `2p ≤ b - a` gives `p < r`. Doubling `y` puts
  `b` outside `[K/2, 9/56]`, so otherwise `b > 9/56`, and the band left by the generator gap
  gives `2p ≤ K - a - 9/56 + (K/2 - 9/28 + b)₊`, again below `2r`.

`K` changes its affine formula at `a = 241/1932`; every gate is affine in `a` on each side. -/

@[expose] public section

open Filter Topology

namespace Erdos361.A6

open Shared

/-- **A6 on `5/42 ≤ a ≤ 143/1127`.** On multiples of 420 with `5/42 ≤ a ≤ 143/1127`,
`P(10/23) ≤ 3/28`. -/
theorem receiver_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 5 / 42 ≤ a)
    (ha' : a ≤ 143 / 1127) : P (10 / 23) ≤ 3 / 28 := by
  classical
  by_contra! hm
  have hp := lt_donor_large hP h420 ha (by linarith) hm
  -- The generator gap `[K, 9/28]`, with `K` affine on each side of `241/1932`.
  obtain ⟨K, hK₁, hK₂, hK⟩ : ∃ K : ℝ, 7 / 23 ≤ K ∧ 3 * (10 / 23 - a - 3 / 28) / 2 ≤ K ∧
      ((K = 7 / 23 ∧ 241 / 1932 ≤ a) ∨ (K = 3 * (10 / 23 - a - 3 / 28) / 2 ∧ a ≤ 241 / 1932)) := by
    rcases le_total a (241 / 1932) with h | h
    · exact ⟨_, by linarith, le_rfl, Or.inr ⟨rfl, h⟩⟩
    · exact ⟨_, le_rfl, by linarith, Or.inl ⟨rfl, h⟩⟩
  have hgap (z : ℕ → ℕ) (Y : ℝ) (hz : ∀ᶠ n in U, z n ∈ S n)
      (hzY : Tendsto (fun n => (z n : ℝ) / n) U (𝓝 Y)) (h₁ : K ≤ Y) (h₂ : Y ≤ 9 / 28) : False :=
    generatorGap_large hP h420 ha (by linarith) hm hz hzY (hK₁.trans h₁) (hK₂.trans h₁) h₂
  -- The Lev block of the short donor.
  obtain ⟨d, j, ρ, y, b, hd, hj, -, hbc, hPb, hlo, hhi, hb, -, hev, hfill⟩ :=
    T3.prefixLevBlock_mem hP (c := 10 / 23 - 2 * a) (by linarith) (by linarith)
  have hy : ∀ᶠ n in U, y n ∈ S n := hev.mono fun n hn => (mem_prefixMembers.mp hn.1).2
  have hcls : ∀ᶠ n in U, ∀ z ∈ S n, 0 < z → z ≤ ⌊(10 / 23 - 2 * a) * n⌋₊ →
      (z : ZMod d) = ρ :=
    hev.mono fun n hn z hz hz0 hzc => natCast_eq_of_differenceStep hn.2.2.1 hn.2.1 hn.2.2.2.2 hz
      hz0 hzc
  have hstraddle (k : ℕ) (hk : 2 * j ≤ k) (hres : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ) :
      1 ≤ (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P (10 / 23 - 2 * a) ∨
        (k : ℝ) * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * P (10 / 23 - 2 * a) ≤ 1 := by
    have h := T3.word_le (m := fun _ => 0) (M := 0) hP (hfill k hk)
      (hres.mono fun n hn => ⟨(S n).zero_mem, by rw [hn]; simp⟩)
      (by simp) one_pos
    rwa [sub_zero] at h
  -- The generator `x + y` puts the donor top below `K - a`.
  have hbK : a + b < K := by
    by_contra! h
    exact hgap (fun n => leastPositive (S n) + y n) (a + b)
      (((leastPositive_actualPeriod hP (by linarith)).mem.and hy).mono fun n hn =>
        (S n).add_mem hn.1 hn.2)
      ((hP.scale.add hb).congr fun n => by push_cast; ring) h (by linarith)
  -- The type has `d j ≤ 3`, since `d j p ≤ b - a < K - 2a < 4p`.
  have hdj : d * j ≤ 3 := by
    have h₁ : ((d * j : ℕ) : ℝ) * P (10 / 23 - 2 * a) < 4 * P (10 / 23 - 2 * a) := by
      push_cast
      rcases hK with ⟨hK, -⟩ | ⟨hK, -⟩ <;> linarith
    have h₂ : ((d * j : ℕ) : ℝ) < 4 := lt_of_mul_lt_mul_right h₁ (by linarith)
    have : d * j < 4 := by exact_mod_cast h₂
    omega
  have hd3 : d ≤ 3 := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj3 : j ≤ 3 := (Nat.le_mul_of_pos_left j hd).trans hdj
  interval_cases d <;> interval_cases j <;> try omega
  · -- `(1, 1)`: the sevenfold interval holds the target.
    rcases hstraddle 7 (by norm_num) (Eventually.of_forall fun n => Subsingleton.elim _ _) with
      h | h <;> push_cast at h hlo hhi <;> rcases hK with ⟨hK, -⟩ | ⟨hK, -⟩ <;> linarith
  · -- `(1, 2)`: the sevenfold interval holds the target.
    rcases hstraddle 7 (by norm_num) (Eventually.of_forall fun n => Subsingleton.elim _ _) with
      h | h <;> push_cast at h hlo hhi <;> rcases hK with ⟨hK, -⟩ | ⟨hK, -⟩ <;> linarith
  · -- `(1, 3)`: the sevenfold interval holds the target.
    rcases hstraddle 7 (by norm_num) (Eventually.of_forall fun n => Subsingleton.elim _ _) with
      h | h <;> push_cast at h hlo hhi <;> rcases hK with ⟨hK, -⟩ | ⟨hK, -⟩ <;> linarith
  · -- `(2, 1)`: the sixfold interval ends at most at the target.
    have hres : ∀ᶠ n : ℕ in U, (n : ZMod 2) = (6 : ℕ) * ρ := h420.mono fun n hn => by
      rw [(ZMod.natCast_eq_zero_iff n 2).mpr ((by norm_num : 2 ∣ 420).trans hn),
        show ((6 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
    push_cast at hlo hhi
    have hU : 6 * a + 4 * (b - a) + 4 * P (10 / 23 - 2 * a) ≤ 1 := by
      rcases hstraddle 6 (by norm_num) hres with h | h <;> push_cast at h <;>
        rcases hK with ⟨hK, -⟩ | ⟨hK, -⟩ <;> linarith
    -- A low top leaves too little span.
    rcases lt_or_ge b (K / 2) with hbK2 | hbK2
    · rcases hK with ⟨hK, -⟩ | ⟨hK, -⟩ <;> linarith
    -- Doubling `y` puts the top above the doubled gap.
    have hbG : 9 / 28 / 2 ≤ b := by
      by_contra! h
      exact hgap (fun n => y n + y n) (2 * b) (hy.mono fun n hn => (S n).add_mem hn hn)
        ((hb.const_mul 2).congr fun n => by push_cast; ring) (by linarith) (by linarith)
    have hband := mul_profile_le_of_generatorGap hP hgap (by linarith)
      (by rcases hK with ⟨hK, -⟩ | ⟨hK, -⟩ <;> linarith) hy hb hbG hbc (by linarith) hPb hcls
    push_cast at hband
    rcases max_cases 0 (K / 2 - 9 / 28 + b) with ⟨hmx, -⟩ | ⟨hmx, -⟩ <;> rw [hmx] at hband <;>
      rcases hK with ⟨hK, -⟩ | ⟨hK, -⟩ <;> linarith
  · -- `(3, 1)`: the sixfold interval holds the target.
    have hres : ∀ᶠ n : ℕ in U, (n : ZMod 3) = (6 : ℕ) * ρ := h420.mono fun n hn => by
      rw [(ZMod.natCast_eq_zero_iff n 3).mpr ((by norm_num : 3 ∣ 420).trans hn),
        show ((6 : ℕ) : ZMod 3) = 0 by decide, zero_mul]
    rcases hstraddle 6 (by norm_num) hres with h | h <;> push_cast at h hlo hhi <;>
      rcases hK with ⟨hK, -⟩ | ⟨hK, -⟩ <;> linarith

end Erdos361.A6
