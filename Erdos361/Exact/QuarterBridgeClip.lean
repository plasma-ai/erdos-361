module

public import Erdos361.UpperBound.Shared.Basic
public import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row18.Fifth
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Rows.T3.Shell
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Erdos361.UpperBound.Rows.Row18.ClippedDonor

/-! # The clipped prefix at equality -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared Row18

set_option maxHeartbeats 1000000 in
theorem quarter_bridge_clip {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s b : ℝ}
    {y : ℕ → ℕ} (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (hhi : s < 4 / 9)
    (hsa : (2 - 3 * s) / 7 ≤ a) (hδ : a ≤ 5 * s / 2 - 1) (hτ : (1 + 7 * a) / 4 < s)
    (hsh : s / 4 - a ≤ P s - P ((1 + 7 * a) / 4)) (hp : s / 4 - a ≤ P (s - 3 * a))
    (hbc : b ≤ s - 3 * a) (hyLim : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b))
    (hyev : ∀ᶠ n in U, y n ∈ S n ∧
      differenceStep (prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊) (leastPositive (S n)) = 1 ∧
        leastPositive (S n) ∈ prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊ ∧
        prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n))
    (hL9 : 1 ≤ 9 * a + 6 * (b - a) - 12 * P (s - 3 * a)) :
    P (a + (1 - 9 * a) / 4) ≤ (1 - 9 * a) / 20 := by
  by_contra! hP'
  set c := a + (1 - 9 * a) / 4 with hc
  have ha : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP ha
  obtain ⟨v, V, haV, hVb, hvLim, hvev⟩ :=
    T3.exists_odd_member hP hyLim (hyev.mono fun n hn => ⟨hn.2.1, hn.2.2.2⟩)
  obtain ⟨d, j, ρ, y', b', hd, hj, -, hbc', -, hwLo, hwHi, -, hxev, hfill⟩ :=
    T3.prefixLevBlock hP (show 0 ≤ c by linarith) (by linarith)
  have hdj : d * j ≤ 4 := by
    by_contra! h
    have h' : (5 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ P c by linarith)]
  -- A nine-term word: `k` clipped terms, `p` donor maxima, `q` odd members and `r` copies of `x`.
  have hword (k : ℕ) (hk : 2 * j ≤ k) (p q r : ℕ)
      (hres : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ + p * (y n : ZMod d) + q * (v n : ZMod d) +
        r * (leastPositive (S n) : ZMod d))
      (hM1 : p * b + q * V + r * a < 1) :
      1 - (p * b + q * V + r * a) ≤ k * a + 2 * j * (b' - a) - j * (j + 1) * d * P c ∨
        k * a + (k - 2 * j) * (b' - a) + j * (j + 1) * d * P c ≤
          1 - (p * b + q * V + r * a) := by
    refine T3.word_le hP (hfill k hk)
      (m := fun n => p * y n + q * v n + r * leastPositive (S n)) ?_ ?_ hM1
    · filter_upwards [hres, hyev, hvev, hx.1] with n hn hyn hvn hxn
      refine ⟨(S n).add_mem ((S n).add_mem ?_ ?_) ?_, ?_⟩
      · simpa using (S n).nsmul_mem hyn.1 p
      · simpa using (S n).nsmul_mem hvn.1 q
      · simpa using (S n).nsmul_mem hxn r
      · rw [hn]
        push_cast
        ring
    · refine (((hyLim.const_mul (p : ℝ)).add (hvLim.const_mul (q : ℝ))).add
        (hP.scale.const_mul (r : ℝ))).congr fun n => ?_
      push_cast
      ring
  have h1res (k p q r : ℕ) (ρ' : ZMod 1) : ∀ᶠ n : ℕ in U, (n : ZMod 1) = k * ρ' +
      p * (y n : ZMod 1) + q * (v n : ZMod 1) + r * (leastPositive (S n) : ZMod 1) :=
    Eventually.of_forall fun _ => Subsingleton.elim _ _
  have h2 : ∀ᶠ n : ℕ in U, (n : ZMod 2) = 0 := h210.mono fun n hn =>
    (ZMod.natCast_eq_zero_iff n 2).mpr ((by norm_num : 2 ∣ 210).trans hn)
  have hpar : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  have hd4 : d ≤ 4 := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj4 : j ≤ 4 := (Nat.le_mul_of_pos_left j hd).trans hdj
  interval_cases d <;> interval_cases j <;> (try omega) <;> norm_num at hwLo hwHi
  · -- Type `(1, 1)`.
    rcases hword 5 (by norm_num) 1 0 3 (h1res _ _ _ _ ρ) (by push_cast; linarith) with h₁ | h₁ <;>
    rcases hword 6 (by norm_num) 1 0 2 (h1res _ _ _ _ ρ) (by push_cast; linarith) with h₂ | h₂ <;>
    rcases hword 6 (by norm_num) 2 0 1 (h1res _ _ _ _ ρ) (by push_cast; linarith) with h₃ | h₃ <;>
    rcases hword 7 (by norm_num) 1 0 1 (h1res _ _ _ _ ρ) (by push_cast; linarith) with h₄ | h₄ <;>
    push_cast at h₁ h₂ h₃ h₄ <;> linarith
  · -- Type `(1, 2)`.
    rcases hword 8 (by norm_num) 1 0 0 (h1res _ _ _ _ ρ) (by push_cast; linarith) with h | h <;>
    push_cast at h <;> linarith
  · -- Type `(1, 3)`.
    rcases hword 9 (by norm_num) 0 0 0 (h1res _ _ _ _ ρ) (by push_cast; linarith) with h | h <;>
    push_cast at h <;> linarith
  · -- Type `(1, 4)`.
    rcases hword 8 (by norm_num) 0 0 1 (h1res _ _ _ _ ρ) (by push_cast; linarith) with h | h <;>
    push_cast at h <;> linarith
  · -- Type `(2, 1)`: by the parities of `x n` and of the donor maximum.
    rcases Ultrafilter.eventually_or.mp (Eventually.of_forall fun n => hpar (y n : ZMod 2))
      with hy | hy <;> rcases hpar ρ with rfl | rfl
    · rcases hword 7 (by norm_num) 1 0 1 (by
        filter_upwards [h2, hxev, hvev, hy] with n hn hx hv hy
        simp only [hn, hy, hv.2, hx.2.1]
        decide) (by push_cast; linarith) with h | h <;> push_cast at h <;> linarith
    · rcases hword 7 (by norm_num) 1 0 1 (by
        filter_upwards [h2, hxev, hvev, hy] with n hn hx hv hy
        simp only [hn, hy, hv.2, hx.2.1]
        decide) (by push_cast; linarith) with h | h <;> push_cast at h <;> linarith
    · rcases hword 3 (by norm_num) 2 0 4 (by
        filter_upwards [h2, hxev, hvev, hy] with n hn hx hv hy
        simp only [hn, hy, hv.2, hx.2.1]
        decide) (by push_cast; linarith) with h₁ | h₁ <;>
      rcases hword 8 (by norm_num) 0 0 1 (by
        filter_upwards [h2, hxev, hvev, hy] with n hn hx hv hy
        simp only [hn, hy, hv.2, hx.2.1]
        decide) (by push_cast; linarith) with h₂ | h₂ <;>
      push_cast at h₁ h₂ <;> linarith
    · rcases hword 3 (by norm_num) 2 1 3 (by
        filter_upwards [h2, hxev, hvev, hy] with n hn hx hv hy
        simp only [hn, hy, hv.2, hx.2.1]
        decide) (by push_cast; linarith) with h₁ | h₁ <;>
      rcases hword 5 (by norm_num) 0 1 3 (by
        filter_upwards [h2, hxev, hvev, hy] with n hn hx hv hy
        simp only [hn, hy, hv.2, hx.2.1]
        decide) (by push_cast; linarith) with h₂ | h₂ <;>
      rcases hword 5 (by norm_num) 1 1 2 (by
        filter_upwards [h2, hxev, hvev, hy] with n hn hx hv hy
        simp only [hn, hy, hv.2, hx.2.1]
        decide) (by push_cast; linarith) with h₃ | h₃ <;>
      push_cast at h₁ h₂ h₃ <;> linarith
  · -- Type `(2, 2)`: eight clipped terms with an even donor member, `x n` or the odd one.
    rcases hpar ρ with rfl | rfl
    · rcases hword 6 (by norm_num) 0 0 3 (by
        filter_upwards [h2, hxev] with n hn hx
        simp only [hn, hx.2.1, Nat.cast_zero, zero_mul, add_zero]
        decide) (by push_cast; linarith) with h | h <;> push_cast at h <;> linarith
    · rcases hword 6 (by norm_num) 0 1 2 (by
        filter_upwards [h2, hxev, hvev] with n hn hx hv
        simp only [hn, hv.2, hx.2.1, Nat.cast_zero, zero_mul, add_zero]
        decide) (by push_cast; linarith) with h | h <;> push_cast at h <;> linarith
  · -- Type `(3, 1)`.
    have h3 : ∀ᶠ n : ℕ in U, (n : ZMod 3) = 0 := h210.mono fun n hn =>
      (ZMod.natCast_eq_zero_iff n 3).mpr ((by norm_num : 3 ∣ 210).trans hn)
    rcases (by decide : ∀ u : ZMod 3, u = 0 ∨ u = 1 ∨ u = 2) ρ with rfl | rfl | rfl <;>
    rcases hword 7 (by norm_num) 0 0 2 (by
        filter_upwards [h3, hxev] with n hn hx
        simp only [hn, hx.2.1, Nat.cast_zero, zero_mul, add_zero]
        decide) (by push_cast; linarith) with h | h <;> push_cast at h <;> linarith
  · -- Type `(4, 1)`: two classes modulo 4 are closed to the shell.
    set τ := (1 + 7 * a) / 4 with hτdef
    set η := (s / 4 - a) / 20 with hη
    have hfill5 := hfill 5 (by norm_num) (1 - s) (1 - τ) (by push_cast; linarith)
      (by push_cast; linarith)
    have hfill4 := hfill 4 (by norm_num) (1 - s - V - η) (1 - τ - V + η) (by push_cast; linarith)
      (by push_cast; linarith)
    have hvI := hvLim.eventually (Ioo_mem_nhds (show V - η < V by linarith)
      (show V < V + η by linarith))
    have hs1 : s + V + η < 1 := by linarith
    have hcls := T3.mul_shell_le_of_classes (m := 4) (k := 2) hP (by linarith) hτ.le
      (fun n => Finset.univ \ {(n : ZMod 4) - 5 * ρ, (n : ZMod 4) - 4 * ρ - v n}) ?_ ?_
    · push_cast at hcls
      linarith
    · filter_upwards [hxev, hvev] with n hx hv
      have hne : (n : ZMod 4) - 5 * ρ ≠ (n : ZMod 4) - 4 * ρ - v n := by
        intro h
        have h' : (v n : ZMod 4) = leastPositive (S n) := by
          rw [hx.2.1]
          linear_combination h
        have h₂ := (ZMod.natCast_eq_natCast_iff _ _ 2).mpr
          (((ZMod.natCast_eq_natCast_iff _ _ 4).mp h').of_dvd (by norm_num))
        rw [hv.2] at h₂
        exact (by decide : ∀ u : ZMod 2, u + 1 ≠ u) _ h₂
      rw [Finset.card_univ_sdiff, Finset.card_pair hne, ZMod.card]
    · filter_upwards [hfill5, hfill4, hvI, hvev, hP.omits, hP.le_atTop (eventually_gt_atTop 0)]
        with n h5 h4 hvn hv hnS hn0
      intro z hz hz₁ hz₂
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      have hzs : (z : ℝ) ≤ s * n :=
        (Nat.cast_le.mpr hz₂).trans (Nat.floor_le (mul_nonneg (by linarith) hn'.le))
      have hzτ : τ * n < z := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hz₁)
      obtain ⟨hv₁, hv₂⟩ := hvn
      rw [lt_div_iff₀ hn'] at hv₁
      rw [div_lt_iff₀ hn'] at hv₂
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or]
      constructor
      · -- The complement in five clipped copies.
        intro hzc
        have hsn := mul_le_mul_of_nonneg_right (show s ≤ 1 by linarith) hn'.le
        have hzn : z ≤ n := by exact_mod_cast (show (z : ℝ) ≤ n by linarith)
        apply hnS
        have hm := h5 (n - z) (by rw [Nat.cast_sub hzn, hzc]; push_cast; ring)
          (by rw [Nat.cast_sub hzn]; linarith [show (1 - s) * (n : ℝ) = n - s * n by ring])
          (by rw [Nat.cast_sub hzn]; linarith [show (1 - τ) * (n : ℝ) = n - τ * n by ring])
        have := (S n).add_mem hm hz
        rwa [Nat.sub_add_cancel hzn] at this
      · -- The complement of the shell point and the odd member in four clipped copies.
        intro hzc
        have hsn := mul_lt_mul_of_pos_right hs1 hn'
        have hzn : z + v n ≤ n := by
          exact_mod_cast (show (z : ℝ) + v n ≤ n by
            linarith [show (s + V + η) * (n : ℝ) = s * n + (V + η) * n by ring])
        apply hnS
        have hm := h4 (n - (z + v n)) (by rw [Nat.cast_sub hzn]; push_cast; rw [hzc]; ring)
          (by
            rw [Nat.cast_sub hzn]
            push_cast
            linarith [show (1 - s - V - η) * (n : ℝ) = n - s * n - (V + η) * n by ring])
          (by
            rw [Nat.cast_sub hzn]
            push_cast
            linarith [show (1 - τ - V + η) * (n : ℝ) = n - τ * n - (V - η) * n by ring])
        have := (S n).add_mem hm ((S n).add_mem hz hv.1)
        rwa [Nat.sub_add_cancel hzn] at this

end Erdos361.Reciprocal
