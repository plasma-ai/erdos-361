module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.Trim
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row1.QuarterCap
import Erdos361.UpperBound.Rows.Row1.TwoWindows
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 1, range 10: large minima from `4/35` to `79/280`

Put `s = 79/280`, `B = 1/20` and `D = 4 s - 1 = 9/70`, and suppose
`P(s) > B` at a scale `a ∈ [4/35, s]` on multiples of 420.

- **Quarter cap.** `Z_a((1 + a)/4) ≤ a/4` (`windowMass_quarter_le`): an excess gives
  `P(s) ≤ (5/17)(s - a) < B` (`prefix_le_of_quarter_excess`).
- **`a ≥ 1/5`.** Reflection about `n/2` pairs the prefix in `[n/5, 3n/10]`, so `P(s) ≤ 1/20`.
- **`s/2 ≤ a ≤ 1/5`.** The prefix lies in the last `x`-window, and `D ≤ a` puts `s` below
  `(1 + a)/4`, so `P(s) ≤ a/4 ≤ B`.
- **`4/35 ≤ a ≤ s/2`.** The top window costs at most `a/4 + (s - (1 + a)/4)₊`, so the donor
  through `s - a` has mass `μ > p`, with `p = 1/56` for `a ≤ D` and `p = B - a/4` above. Its Lev
  type is `(1, 1)`, or `(1, 2)` or `(2, 1)` for `a ≤ D`. Seven, seven and eight copies give a Lev
  interval containing the target; for `(1, 1)` and `a ≤ 1/8` the interval is longer than `x`,
  and padding by `x` reaches the target.

Zero margins: `s - 2a ≤ 3/56` at `a = 4/35`, and both the `(1, 1)` right endpoint `7 (a + μ)`
against `1` and the width `7 μ` against `a` at `a = 1/8`. Each is strict through the strict
excess `μ > p`. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row1

open Shared

/-- **Quarter cap.** On multiples of 420 with `P(79/280) > 1/20` at a scale
`a ∈ [4/35, 79/280]`, the last `x`-window through `(1 + a)/4` carries at most `a/4`. -/
theorem windowMass_quarter_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (hex : 1 / 20 < P (79 / 280))
    (ha : 4 / 35 ≤ a) (has : a ≤ 79 / 280) : windowMass P a ((1 + a) / 4) ≤ a / 4 := by
  by_contra! hgt
  have h := (prefix_le_of_quarter_excess hP h420 (leastPositive_actualPeriod hP (by linarith))
    le_rfl (by linarith) (by linarith) has hgt).1
  linarith

/-- A run of consecutive members at least as long as a positive member `x`, starting at or below
`n`, reaches `n` by padding with `x`. -/
theorem mem_of_long_run {S : AddSubmonoid ℕ} {n x lo hi : ℕ} (hx : x ∈ S) (hx0 : 0 < x)
    (hrun : ∀ z, lo ≤ z → z ≤ hi → z ∈ S) (hlo : lo ≤ n) (hlong : lo + x ≤ hi + 1) : n ∈ S := by
  by_cases h : n ≤ hi
  · exact hrun n hlo h
  obtain ⟨k, hk⟩ : ∃ k, k = (n - hi + x - 1) / x := ⟨_, rfl⟩
  have h₁ : k * x ≤ n - hi + x - 1 := hk ▸ Nat.div_mul_le_self _ x
  have h₂ : n - hi + x - 1 < k * x + x := hk ▸ Nat.lt_div_mul_add hx0
  have hkx : k * x ∈ S := by simpa only [smul_eq_mul] using S.nsmul_mem hx k
  have hsum := S.add_mem (hrun (n - k * x) (by omega) (by omega)) hkx
  rwa [Nat.sub_add_cancel (show k * x ≤ n by omega)] at hsum

/-- **Row 1, range 10.** On multiples of 420, scales in `[4/35, 79/280]` give
`P(79/280) ≤ 1/20`. -/
theorem scaled_largeMinima :
    ScaledPrefixBound 420 (79 / 280) (1 / 20) (4 / 35) (79 / 280) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hS _ haLo haHi hex => ?_
  classical
  have h420 : ∀ᶠ n in U, 420 ∣ n := hS.mono fun _ h => h.1
  have hxpos : ∀ᶠ n in U, 0 < leastPositive (S n) := hS.mono fun _ h => h.2
  have hpos : ∀ᶠ n in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have ha0 : 0 < a := by linarith
  have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
  -- Reflection about `n/2` for `a ≥ 1/5`.
  rcases le_total (1 / 5) a with h5 | h5
  · have homit : ∀ᶠ n in (U : Filter ℕ), ¬ MemInt (S n) ((n / 2 : ℕ) : ℤ) := by
      filter_upwards [hP.omits, h420] with n hn h2n
      rintro ⟨m, hm, hmeq⟩
      have hm' : m = n / 2 := by exact_mod_cast hmeq
      obtain ⟨k, rfl⟩ := h2n
      apply hn
      have hsum := (S (420 * k)).add_mem hm hm
      rwa [hm', show 420 * k / 2 + 420 * k / 2 = 420 * k by omega] at hsum
    have hμ : Tendsto (fun n : ℕ => ((((n / 2 : ℕ) : ℤ)) : ℝ) / n) U (𝓝 (2 * (1 / 4))) := by
      rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
      refine tendsto_div_of_abs_sub_le (K := 1) hP.le_atTop (Eventually.of_forall fun n => ?_)
      have h₁ : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 2
      have h₂ : (n : ℝ) < ((n / 2 : ℕ) : ℝ) * 2 + 2 := by
        exact_mod_cast (show n < n / 2 * 2 + 2 by omega)
      rw [Int.cast_natCast, abs_le]
      constructor <;> linarith
    have hpair := pairCountOmittedLimit hP.toIsProfile homit hμ (α := 1 / 5) (β := 3 / 10)
      (by norm_num) (by norm_num)
    rw [show (2 : ℝ) * (1 / 4) - 1 / 5 = 3 / 10 by norm_num,
      show (2 : ℝ) * (1 / 4) - 3 / 10 = 1 / 5 by norm_num, hzero (1 / 5) h5] at hpair
    linarith [profile_monotone hP.toIsProfile (show (79 / 280 : ℝ) ≤ 3 / 10 by norm_num)]
  -- The top window through `s` costs at most `a/4 + (s - (1 + a)/4)₊`.
  obtain ⟨hmono, hlip, -⟩ :=
    windowMassBounds (U : Filter ℕ) S P _ a hP.toIsProfile (leastPositive_actualPeriod hP ha0)
  have hcap := windowMass_quarter_le hP h420 hex haLo haHi
  have htop : windowMass P a (79 / 280) ≤ a / 4 + max 0 (79 / 280 - (1 + a) / 4) := by
    rcases le_total (79 / 280) ((1 + a) / 4) with h | h
    · linarith [hmono h, le_max_left 0 (79 / 280 - (1 + a) / 4)]
    · linarith [hlip _ _ h, le_max_right 0 (79 / 280 - (1 + a) / 4)]
  unfold windowMass at htop
  -- The prefix lies in the last window for `a ≥ s/2`.
  rcases le_total (79 / 560) a with hhalf | hhalf
  · rw [hzero (79 / 280 - a) (by linarith),
      max_eq_left (show 79 / 280 - (1 + a) / 4 ≤ 0 by linarith)] at htop
    linarith
  -- The donor through `s - a`.
  set c := 79 / 280 - a with hc
  have hμ₁ (h : a ≤ 9 / 70) : 1 / 56 < P c := by
    rw [max_eq_right (show 0 ≤ 79 / 280 - (1 + a) / 4 by linarith)] at htop
    linarith
  have hμ₂ (h : 9 / 70 ≤ a) : 1 / 20 - a / 4 < P c := by
    rw [max_eq_left (show 79 / 280 - (1 + a) / 4 ≤ 0 by linarith)] at htop
    linarith
  have hm : 0 < P c := by
    rcases le_total a (9 / 70) with h | h
    · linarith [hμ₁ h]
    · linarith [hμ₂ h]
  obtain ⟨y, b, hab, hbc, -, hbLim, hwLim, hblock⟩ := exists_prefixTop hP (by linarith) hm
  let E (n : ℕ) := ⌊c * n⌋₊
  let X (n : ℕ) := prefixMembers (S n) (E n)
  let x (n : ℕ) := leastPositive (S n)
  obtain ⟨d, j, ρ, hd, hj, -, -, -, hwLo, -, hnsmul, hends⟩ :=
    levLimitingBlock U X x y (P c) a (b - a) hP.le_atTop hblock (hP.tendsto c) hm hP.scale hwLim
  -- The Lev block of the donor has `d j ≤ 2`; zero margin in `s - 2a ≤ 3/56` at `4/35`.
  have hjd : d * j ≤ 2 := by
    by_contra! h
    have h' : (3 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    have h'' := mul_le_mul_of_nonneg_right h' hm.le
    rcases le_total a (9 / 70) with ha' | ha'
    · linarith [hμ₁ ha']
    · linarith [hμ₂ ha']
  have hd2 : d ≤ 2 := (Nat.le_mul_of_pos_right d hj).trans hjd
  have hj2 : j ≤ 2 := (Nat.le_mul_of_pos_left j hd).trans hjd
  -- The members of a Lev interval in the class of `k ρ`.
  have hrun (k : ℕ) (hk : 2 * j ≤ k) : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = k * ρ →
      k * x n + d * levEndpoint ((y n - x n) / d) (X n).card ≤ z →
      z + d * levEndpoint ((y n - x n) / d) (X n).card ≤ k * y n → z ∈ S n := by
    filter_upwards [hnsmul k hk] with n hn z hz hlo hhi
    exact Anchors.mem_of_mem_nsmul (fun w hw => (mem_prefixMembers.mp hw).2) (hn z hz hlo hhi)
  -- A Lev interval whose limiting endpoints straddle `1` in the class of the target hits it.
  have hhit (k : ℕ) (hk : 2 * j ≤ k) (hρ : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ)
      (hlo : (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P c < 1)
      (hhi : 1 < (k : ℝ) * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * P c) :
      False := by
    let Γ (n : ℕ) := d * levEndpoint ((y n - x n) / d) (X n).card
    have hLo := (hends k).1.eventually (gt_mem_nhds hlo)
    have hHi := (hends k).2.eventually (lt_mem_nhds hhi)
    have hEv := ((((hpos.and hP.omits).and hρ).and (hrun k hk)).and hLo).and hHi
    obtain ⟨n, ⟨⟨⟨⟨⟨hn, hnS⟩, hnr⟩, hnb⟩, hnlower⟩, hnupper⟩⟩ := hEv.exists
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hL : ((k * x n + Γ n : ℕ) : ℝ) / n < 1 := hnlower
    have hZ : 1 < ((k * y n : ℕ) : ℝ) / n - (Γ n : ℝ) / n := hnupper
    rw [div_lt_iff₀ hn', one_mul] at hL
    rw [← sub_div, lt_div_iff₀ hn', one_mul] at hZ
    have hL' : k * x n + Γ n ≤ n := by exact_mod_cast hL.le
    have hZ' : n + Γ n ≤ k * y n := by
      exact_mod_cast (show (n : ℝ) + Γ n ≤ ((k * y n : ℕ) : ℝ) by linarith)
    exact hnS (hnb n hnr hL' hZ')
  -- For `d = 1`, a Lev interval starting below the target and longer than `x` reaches it by
  -- padding with `x`.
  have hpad (k : ℕ) (hk : 2 * j ≤ k) (hd1 : d = 1)
      (hlo : (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P c < 1)
      (hlong : (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P c + a <
        k * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * P c) :
      False := by
    subst hd1
    let Γ (n : ℕ) := 1 * levEndpoint ((y n - x n) / 1) (X n).card
    have hLo := (hends k).1.eventually (gt_mem_nhds hlo)
    have hlen := (((hends k).2.sub (hends k).1).sub hP.scale).eventually (lt_mem_nhds
      (show (0 : ℝ) < k * a + (k - 2 * j) * (b - a) + j * (j + 1) * (1 : ℕ) * P c -
        (k * a + 2 * j * (b - a) - j * (j + 1) * (1 : ℕ) * P c) - a by linarith))
    have hEv := ((((hpos.and hP.omits).and hxpos).and (hrun k hk)).and hLo).and hlen
    obtain ⟨n, ⟨⟨⟨⟨⟨hn, hnS⟩, hxn⟩, hnr⟩, hnlower⟩, hnlen⟩⟩ := hEv.exists
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hL : ((k * x n + Γ n : ℕ) : ℝ) / n < 1 := hnlower
    have hW : 0 < ((k * y n : ℕ) : ℝ) / n - (Γ n : ℝ) / n - ((k * x n + Γ n : ℕ) : ℝ) / n -
        (x n : ℝ) / n := hnlen
    rw [div_lt_iff₀ hn', one_mul] at hL
    rw [← sub_div, ← sub_div, ← sub_div, lt_div_iff₀ hn', zero_mul] at hW
    have hL' : k * x n + Γ n ≤ n := by exact_mod_cast hL.le
    have hW' : k * x n + Γ n + x n + Γ n < k * y n := by
      have : ((k * x n + Γ n + x n + Γ n : ℕ) : ℝ) < ((k * y n : ℕ) : ℝ) := by
        push_cast at hW ⊢
        linarith
      exact_mod_cast this
    exact hnS (mem_of_long_run (x := x n) (lo := k * x n + Γ n) (hi := k * y n - Γ n)
      (leastPositive_mem (S n)) hxn
      (fun z hz₁ hz₂ => hnr z (Subsingleton.elim _ _) hz₁ (show z + Γ n ≤ k * y n by omega)) hL'
      (by omega))
  interval_cases d <;> interval_cases j
  · -- Type `(1, 1)` with seven copies.
    norm_num at hwLo
    rcases le_total (9 / 70) a with ha' | ha'
    · have hμ := hμ₂ ha'
      exact hhit 7 (by norm_num) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
        (by norm_num; linarith) (by norm_num; linarith)
    have hμ := hμ₁ ha'
    rcases le_total (1 / 8) a with h8 | h8
    · -- Zero margin in the right endpoint `7 (a + μ)` against `1` at `1/8`.
      exact hhit 7 (by norm_num) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
        (by norm_num; linarith) (by norm_num; linarith)
    · -- Zero margin in the width `7 μ` against `a` at `1/8`.
      exact hpad 7 (by norm_num) rfl (by norm_num; linarith) (by norm_num; linarith)
  · -- Type `(1, 2)` with seven copies, only below `9/70`.
    norm_num at hwLo
    rcases le_total a (9 / 70) with ha' | ha'
    · have hμ := hμ₁ ha'
      exact hhit 7 (by norm_num) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
        (by norm_num; linarith) (by norm_num; linarith)
    · linarith [hμ₂ ha']
  · -- Type `(2, 1)` with eight copies, only below `9/70`: the target is even.
    norm_num at hwLo
    rcases le_total a (9 / 70) with ha' | ha'
    · have hμ := hμ₁ ha'
      have hρ : ∀ᶠ n : ℕ in U, (n : ZMod 2) = (8 : ℕ) * ρ := by
        filter_upwards [h420] with n hn
        rw [show ((8 : ℕ) : ZMod 2) = 0 by decide, zero_mul, ZMod.natCast_eq_zero_iff]
        exact (show 2 ∣ 420 by norm_num).trans hn
      exact hhit 8 (by norm_num) hρ (by norm_num; linarith) (by norm_num; linarith)
    · linarith [hμ₂ ha']
  · omega

end Erdos361.Row1
