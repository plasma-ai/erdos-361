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

/-! # Row 18: the clipped donor

On multiples
of 210 with `s ≤ 4/9`, suppose `P(s) > B = s/4` at a scale `a < B` with `r = B - a`,
`δ = 1 - 9B < r` and `Q = (1 - 9a)/4 = (9r + δ)/4`, so `9r/4 ≤ Q < 5r/2`. Four reversed windows
through `τ = (1 + 7a)/4 = 4a + Q` leave the shell `(τ, s]` above `r`, and the donor through
`s - 3a = a + 4r` has mass `p > r`, step one and Lev parameter three, so its span `W` has
`6W ≥ 4Q + 12p`.

- The donor clipped at `a + Q` carries at most `Q/5` (`clippedPrefix_le`). Otherwise its step
  `d` and Lev parameter `j` have `d j ≤ 4`, and nine-term words hit the target: each places
  `h` terms in the clipped `h`-fold Lev interval, the others being copies of the donor
  maximum, of a donor member at odd distance from `x n`, and of `x n`. These words close every
  type with `d ≤ 3` by `linarith`. At `d = 4` the complements of a shell point in five clipped
  copies, and in four copies and the odd member, close two classes modulo 4 to the shell,
  which then carries at most `(4r - Q)/2 < r`.
- The donor above the clipped prefix carries more than `(1 - Q/(5r)) r`, so it has a member at an
  offset in `[Q, 3r + Q/5]` over `a`. Reflection in `n` minus that member bounds the shell by
  `5r/4`.
- The triples `(τ, τ, τ - 2a)` and `(τ, τ - a, τ - a)` have purity height `a + Q + eΔ`, which is
  at most the donor maximum since the donor has step one (`triple_le_of_stepOne`). So each costs
  at most `a + (4r - Q)/8`, and with the half pair through `τ - a`, `τ - 2a` the three windows
  below `τ` carry at most `9a/10 + 3(4r - Q)/40`.

In all, `P(s) ≤ Q/5 + 9a/10 + 3(4r - Q)/40 + 5r/4 ≤ a + r` once `a ≥ 69r/8`, which holds for
`a > (4s - 2/3)/11` with `δ < r` (`clippedDonor_false`). -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row18

open Shared

/-- **A triple below a donor of step one.** On multiples of 210, take a standing profile of scale
`a > 0` and cutoffs `t₀, t₁, t₂ ≥ 0` with `2 tᵢ ≤ 1 + a` and `t₀ + t₁ + t₂ ≤ 1 + a`. Suppose the
prefix through `c` has difference step one from the least positive member and lies in
`[x n, y n]`, with `y n` of scale `b < 1`. If `b - H ≤ W` with `H = 1 - (t₀ + t₁ + t₂) + 2a` and
`W ≥ 0`, the three windows carry at most `a + W/8`. An excess `δ` saturates the triple with index
`e ≥ 8`, and members below the purity height `H + eδ` have label zero. Since the prefix has step
one, not all its members have label zero, so `H + eδ ≤ b`. -/
theorem triple_le_of_stepOne {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a b c t₀ t₁ t₂ W : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a)
    (h210 : ∀ᶠ n in U, 210 ∣ n) (ha : 0 < a) (h₀ : 0 ≤ t₀) (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂)
    (h₀a : 2 * t₀ ≤ 1 + a) (h₁a : 2 * t₁ ≤ 1 + a) (h₂a : 2 * t₂ ≤ 1 + a)
    (hsum : t₀ + t₁ + t₂ ≤ 1 + a) (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b)) (hb : b < 1)
    (hstep : ∀ᶠ n in U,
      differenceStep (prefixMembers (S n) ⌊c * n⌋₊) (leastPositive (S n)) = 1 ∧
        leastPositive (S n) ∈ prefixMembers (S n) ⌊c * n⌋₊ ∧
        prefixMembers (S n) ⌊c * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n))
    (hW : b - (1 - (t₀ + t₁ + t₂) + 2 * a) ≤ W) (hW0 : 0 ≤ W) :
    windowMass P a t₀ + windowMass P a t₁ + windowMass P a t₂ ≤ a + W / 8 := by
  classical
  by_contra! hgt
  set δ := windowMass P a t₀ + windowMass P a t₁ + windowMass P a t₂ - a with hδdef
  have hδ : 0 < δ := by linarith
  have hl := hP.le_atTop
  have hx := leastPositive_actualPeriod hP ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  set tv : Fin 3 → ℝ := ![t₀, t₁, t₂] with htv
  have htv0 (i : Fin 3) : 0 ≤ tv i ∧ 2 * tv i ≤ 1 + a := by
    fin_cases i <;> simp [htv] <;> constructor <;> linarith
  have htvsum : ∑ i, tv i = t₀ + t₁ + t₂ := by
    simp [htv, Fin.sum_univ_three]
  obtain ⟨T, -, hTlim, hbudget, hnest, -⟩ := inwardTrim U S P _ a (fun n => n) 1 3 tv
    hP.toIsProfile hx hone (by linarith) (fun i => (htv0 i).1) (by rw [htvsum]; linarith)
  obtain ⟨e, -, -, θ, he0, -, hθ, -, ⟨-, hed, he4⟩, -, -, -, hpure⟩ :=
    T3.saturatedTriple 210 U S P a _ a δ tv T hP h210 hx hTlim hbudget
      (fun i j h => Eventually.of_forall (hnest i j h))
      (by
        simp [htv, Fin.sum_univ_three, hδdef]) hδ
  have he8 : (8 : ℝ) ≤ e := by
    exact_mod_cast T3.eight_le_of_not_dvd_210 he0 hed (he4 (by norm_num) htv0)
  rw [htvsum] at hpure
  -- The purity height is at most `b`: otherwise the whole prefix has label zero.
  have hH : 1 - (t₀ + t₁ + t₂) + 2 * a + e * δ ≤ b := by
    by_contra! hbH
    have hgap : Tendsto (fun n => (1 - (t₀ + t₁ + t₂) + 2 * a + e * δ) - θ n / n -
        (y n : ℝ) / n) U (𝓝 ((1 - (t₀ + t₁ + t₂) + 2 * a + e * δ) - 0 - b)) :=
      (tendsto_const_nhds.sub hθ).sub hy
    obtain ⟨n, hgn, hyn, hpn, hst, hn0⟩ :=
      ((hgap.eventually (lt_mem_nhds (show (0 : ℝ) <
        (1 - (t₀ + t₁ + t₂) + 2 * a + e * δ) - 0 - b by linarith))).and
        ((hy.eventually (gt_mem_nhds hb)).and
          (hpure.and (hstep.and (hl (eventually_gt_atTop 0)))))).exists
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hyH : (y n : ℝ) < (1 - (t₀ + t₁ + t₂) + 2 * a + e * δ) * n - θ n := by
      have h := mul_lt_mul_of_pos_right hgn hn'
      rw [zero_mul, sub_mul, sub_mul, div_mul_cancel₀ _ hn'.ne', div_mul_cancel₀ _ hn'.ne'] at h
      linarith
    have hyn' : y n ≤ n := by
      rw [div_lt_one hn'] at hyn
      exact_mod_cast hyn.le
    have hz : ∀ z ∈ prefixMembers (S n) ⌊c * n⌋₊, e ∣ z := by
      intro z hz
      have hzy := (Finset.mem_Icc.mp (hst.2.2 hz)).2
      rw [← ZMod.natCast_eq_zero_iff]
      by_contra h0
      have h₁ := hpn z (mem_prefixMembers.mp hz).2 (hzy.trans hyn') h0
      have h₂ : (z : ℝ) ≤ y n := by exact_mod_cast hzy
      linarith
    have h1 : e ∣ differenceStep (prefixMembers (S n) ⌊c * n⌋₊) (leastPositive (S n)) :=
      Finset.dvd_gcd fun z hz' => Nat.dvd_sub (hz z hz') (hz _ hst.2.1)
    rw [hst.1, Nat.dvd_one] at h1
    rw [h1] at he8
    norm_num at he8
  have := mul_le_mul_of_nonneg_right he8 hδ.le
  linarith

/-- **The clipped donor.** On multiples of 210 with `s ≤ 4/9`, at a scale `(2 - 3s)/7 ≤ a` with
`a < 5s/2 - 1`, `τ = (1 + 7a)/4 < s` and a shell `(τ, s]` above `r = s/4 - a`, let the donor
through `s - 3a` have mass above `r`, step one, Lev parameter three and maximum `y n` of scale
`b`. Then the donor clipped at `a + Q`, `Q = (1 - 9a)/4`, carries at most `Q/5`. -/
theorem clippedPrefix_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s b : ℝ}
    {y : ℕ → ℕ} (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (hhi : s ≤ 4 / 9)
    (hsa : (2 - 3 * s) / 7 ≤ a) (hδ : a < 5 * s / 2 - 1) (hτ : (1 + 7 * a) / 4 < s)
    (hsh : s / 4 - a < P s - P ((1 + 7 * a) / 4)) (hp : s / 4 - a < P (s - 3 * a))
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

/-- **The clipped donor is excluded.** On multiples of 210 with `s ≤ 4/9`, at a scale
`(2 - 3s)/7 ≤ a` with `(4s - 2/3)/11 < a < 5s/2 - 1` and `τ = (1 + 7a)/4 < s`, the excess
`P(s) > s/4` cannot leave a shell `(τ, s]` above `r = s/4 - a` together with a donor through
`s - 3a` of mass above `r`, step one and Lev parameter three. -/
theorem clippedDonor_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s b : ℝ}
    {y : ℕ → ℕ} (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (hhi : s ≤ 4 / 9)
    (hR : s / 4 < P s) (hsa : (2 - 3 * s) / 7 ≤ a)
    (hA : (4 * s - 2 / 3) / 11 < a) (hδ : a < 5 * s / 2 - 1) (hτ : (1 + 7 * a) / 4 < s)
    (hsh : s / 4 - a < P s - P ((1 + 7 * a) / 4)) (hp : s / 4 - a < P (s - 3 * a))
    (hbc : b ≤ s - 3 * a) (hyLim : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b))
    (hyev : ∀ᶠ n in U, y n ∈ S n ∧
      differenceStep (prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊) (leastPositive (S n)) = 1 ∧
        leastPositive (S n) ∈ prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊ ∧
        prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n))
    (hL9 : 1 ≤ 9 * a + 6 * (b - a) - 12 * P (s - 3 * a)) : False := by
  have ha : 0 < a := by linarith
  have hQ := clippedPrefix_le hP h210 hhi hsa hδ hτ hsh hp hbc hyLim hyev hL9
  -- A donor member at an offset in `[Q, 3r + Q/5]` reflects the shell to at most `5r/4`.
  have hband : P (a + (1 - 9 * a) / 4) < P (a + 3 * (s / 4 - a) + (1 - 9 * a) / 20) := by
    have := profile_sub_le hP.toIsProfile
      (show a + 3 * (s / 4 - a) + (1 - 9 * a) / 20 ≤ s - 3 * a by linarith)
    linarith
  obtain ⟨z, Y, hαY, hYβ, hzS, hzY⟩ :=
    T3.exists_member_of_lt hP (show 0 ≤ a + (1 - 9 * a) / 4 by linarith) (by linarith) hband
  have hrefl := T3.shell_le_of_reflect_mem hP hzS hzY (s := s) (δ := s - (1 + 7 * a) / 4)
    (by linarith) (by linarith)
  rw [sub_sub_cancel] at hrefl
  have hshell : P s - P ((1 + 7 * a) / 4) ≤ 5 * (s / 4 - a) / 4 :=
    hrefl.trans (max_le (by linarith) (by linarith))
  -- The two triples and the half pair below `τ`.
  have hstep := hyev.mono fun n hn => hn.2
  have hT₁ := triple_le_of_stepOne hP h210 ha (t₀ := (1 + 7 * a) / 4) (t₁ := (1 + 7 * a) / 4)
    (t₂ := (1 + 7 * a) / 4 - 2 * a) (W := s - 4 * a - (1 - 9 * a) / 4) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hyLim
    (by linarith) hstep (by linarith) (by linarith)
  have hT₂ := triple_le_of_stepOne hP h210 ha (t₀ := (1 + 7 * a) / 4)
    (t₁ := (1 + 7 * a) / 4 - a) (t₂ := (1 + 7 * a) / 4 - a) (W := s - 4 * a - (1 - 9 * a) / 4)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) hyLim (by linarith) hstep (by linarith) (by linarith)
  have hpair := pair_le hP h210 (by linarith) hhi hR ha (u := (1 + 7 * a) / 4 - a)
    (v := (1 + 7 * a) / 4 - 2 * a) (by linarith) (by linarith) (by linarith) (by linarith)
  have hτ3 : (1 + 7 * a) / 4 - 2 * a - a = a + (1 - 9 * a) / 4 := by ring
  have hτ2 : (1 + 7 * a) / 4 - a - a = (1 + 7 * a) / 4 - 2 * a := by ring
  simp only [windowMass, hτ3, hτ2] at hT₁ hT₂ hpair
  linarith

end Erdos361.Row18
