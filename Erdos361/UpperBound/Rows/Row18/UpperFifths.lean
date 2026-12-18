module

public import Erdos361.UpperBound.General.ShortDonor
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row18.Donor
import Erdos361.UpperBound.Rows.Row18.MixedCaps
import Erdos361.UpperBound.Rows.Row18.Sixfold
import Erdos361.UpperBound.Rows.Row18.Terminal
import Erdos361.UpperBound.Rows.T3.Gaps
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Row 18: the upper fifths

On multiples of 210 with
`s ∈ [3/7, 4/9]` and a least positive member of scale `11s/40 ≤ a ≤ E = (9s - 2)/14`, suppose
`m = P(s) > s/4`. The mixed caps give `p = P(s - 2a) > r = s/3 - a`, so the donor through
`s - 2a`, of span `w ≤ 3r`, has type `(1, 1)`, `(1, 2)` or `(2, 1)`.

- At `a ≥ (4 - 3s)/20` the pure triple at the period `2x` and the shell `(t, s]`,
  `t = (1 + 2a)/3`, reflected in `n - x` leave more than half the host width `(1 - 7a)/3` in the
  prefix through `t - 2a`, whose sevenfold Lev interval holds the target
  (`profile_le_pureShell`).
- Type `(2, 1)` is `Row18.twoOne_false`, and type `(1, 1)` hits at seven copies.
- Type `(1, 2)` hits at seven copies when `a ≤ 1 - 2s`. Otherwise `U₆ ≤ 1 ≤ L₇`, so
  `18p ≤ 1 - 5a`, which excludes `a ≤ (6s - 1)/13`. Up to `a = 3s/10` the sixfold short donor
  (`Row18.sixfold_le`) leaves at most `a/9 ≤ r` or `r`. Above it, `oneTwo_false`.

In `oneTwo_false`, the doubled top through `v = 1 - 2s + a` gives `2z₀ + P(v) ≤ a`, since an
excess leaves `4e(m - s/4) ≤ (1 - q)a + (12q - 3e)r < 0` once `a > 6r`. The fivefold gap
`(1 - 5a - w - 6p, 1 - 5a - 4w + 6p)` holds `v`, so the shell `U` above `v` starts at its top
`I_u`, and `3m ≤ 2a + 2p + U`. A member `3x + o` with `o/n` near `γ ∈ (L, T)`,
`L = 8w - 8p - K - 11r`, `T = K + 5r - 4p`, `K = 1 - 13s/6`, would bound `U` by reflection in
`n - 3x - o` and give `m ≤ s/4`. The members `3x` and `2x + max D` then give `0 ≤ L` and
`T ≤ w`, and the finite pairing count `T3.profile_le_of_band` gives
`p ≤ L/2 + w - T + 3η/2 ≤ (9r - 3K)/2 + 3η/2 < r`, as `r ≤ s/30` and `3K - 7s/30 ≥ 1/135`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row18

open Shared

/-- **The terminal range of the upper fifths**. On multiples of 210 with `s ∈ [3/7, 4/9]`, a
standing profile of scale `(4 - 3s)/20 ≤ a ≤ 1/7` has `P(s) ≤ s/4`. -/
theorem profile_le_pureShell {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (hlo : 3 / 7 ≤ s)
    (hhi : s ≤ 4 / 9) (has : (4 - 3 * s) / 20 ≤ a) (ha7 : a ≤ 1 / 7) : P s ≤ s / 4 := by
  by_contra! hR
  have ha : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP ha
  -- The actual period `2x` and its pure triple at `t = (1 + 2a)/3`.
  have h2x : IsActualPeriod U S (fun n => 2 * leastPositive (S n)) (2 * a) := by
    refine ⟨hx.mem.mono fun n hn => ?_, ?_, by linarith⟩
    · show 2 * leastPositive (S n) ∈ S n
      rw [two_mul]
      exact (S n).add_mem hn hn
    · simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hx.tendsto.const_mul 2
  have ht : P ((1 + 2 * a) / 3) - P ((1 + 2 * a) / 3 - 2 * a) ≤ 2 * a / 3 :=
    T3.pureTriple (by norm_num : 10 ∣ 210) U S P a _ (2 * a) ((1 + 2 * a) / 3) hP h210 h2x
      (by linarith) (by linarith) (by linarith)
  -- The shell `(t, s]` reflected in `n - x`.
  have hsh := T3.shell_le_of_reflect 1 hP (s := s) (δ := s - (1 + 2 * a) / 3) (by linarith)
    (by linarith)
  rw [sub_sub_cancel] at hsh
  push_cast at hsh
  -- The prefix through `t - 2a` has more than half its host width `(1 - 7a)/3`.
  have hc : (1 - 7 * a) / 6 < P ((1 + 2 * a) / 3 - 2 * a) := by
    rcases max_cases (s - (1 - 1 * a) / 2) ((1 - 1 * a) / 2 - s + (s - (1 + 2 * a) / 3)) with
      ⟨hmx, -⟩ | ⟨hmx, -⟩ <;> rw [hmx] at hsh <;> linarith
  have hlev := two_mul_profile_le hP (c := (1 + 2 * a) / 3 - 2 * a) (by linarith) (by linarith)
    (by linarith)
  linarith

/-- **The last donor of step one and Lev parameter two**. On multiples of 210 with `s ≤ 4/9`,
a scale `max(3s/10, 1 - 2s) < a < (4 - 3s)/20` and `P(s) > s/4` under the mixed caps, a donor
through `s - 2a` from the least positive member to its greatest members `y n`, of span
`w = b - a ≥ 2p`, whose fivefold Lev interval is filled, is impossible. -/
theorem oneTwo_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s b : ℝ}
    {y : ℕ → ℕ} (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (hhi : s ≤ 4 / 9)
    (hR : s / 4 < P s) (ha₁ : 3 * s / 10 < a) (ha₂ : 1 - 2 * s < a) (ha₃ : a < (4 - 3 * s) / 20)
    (hV : 2 * (P s - P (s - a)) + P (s - 2 * a) ≤ a)
    (hU : (P s - P (s - a)) + 2 * (P (s - a) - P (s - 2 * a)) ≤ a)
    (hbc : b ≤ s - 2 * a) (hwLo : 2 * P (s - 2 * a) ≤ b - a)
    (hwLim : Tendsto (fun n => ((y n - leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (b - a)))
    (hyev : ∀ᶠ n in U, y n ∈ prefixMembers (S n) ⌊(s - 2 * a) * n⌋₊ ∧
      prefixMembers (S n) ⌊(s - 2 * a) * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n))
    (hfill : ∀ lo hi : ℝ, 5 * a + 4 * (b - a) - 6 * P (s - 2 * a) < lo →
      hi < 5 * a + (b - a) + 6 * P (s - 2 * a) →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, lo * n ≤ z → (z : ℝ) ≤ hi * n → z ∈ S n) :
    False := by
  have ha : 0 < a := by linarith
  have hxP := leastPositive_actualPeriod hP ha
  have hzero (z : ℝ) (hz : z ≤ a) : P z = 0 :=
    profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale z hz
  have h3 := hzero (s - 2 * a - a) (by linarith)
  have hp : s / 3 - a < P (s - 2 * a) := by linarith
  -- The doubled top through `v = 1 - 2s + a` carries at most one period.
  have hcap : 2 * (P s - P (s - a)) + (P (1 - 2 * s + a) - P (1 - 2 * s + a - a)) ≤ a := by
    by_contra! hΔ
    obtain ⟨e, q, he8, hq1, hq3, hz, hEp⟩ := twoTop_short hP h210 ha (v := 1 - 2 * s + a)
      (by linarith) (by linarith) (by linarith) (by linarith) hΔ
    set Δ := 2 * (P s - P (s - a)) + (P (1 - 2 * s + a) - P (1 - 2 * s + a - a)) - a with hΔdef
    have heΔ := mul_nonneg (show (0 : ℝ) ≤ e by linarith) (show 0 ≤ Δ by linarith)
    have hM := mul_le_mul_of_nonneg_left (max_le (show (0 : ℝ) ≤ s - 3 * a by linarith)
      (show s - 2 * a - (1 - (2 * s + (1 - 2 * s + a)) + 2 * a + e * Δ) ≤ s - 3 * a by linarith))
      (show (0 : ℝ) ≤ q - 1 by linarith)
    have h₁ := mul_pos (show (0 : ℝ) < e by linarith) (show 0 < P s - s / 4 by linarith)
    have h₂ := mul_nonneg (show (0 : ℝ) ≤ q - 1 by linarith)
      (show 0 ≤ a - 6 * (s / 3 - a) by linarith)
    have h₃ := mul_nonneg (show (0 : ℝ) ≤ e + 1 - 3 * q by linarith)
      (show 0 ≤ s / 3 - a by linarith)
    have h₄ := mul_nonneg (show (0 : ℝ) ≤ e - 8 by linarith) (show 0 ≤ s / 3 - a by linarith)
    have h₅ := mul_le_mul_of_nonneg_left hU (show (0 : ℝ) ≤ 2 * e by linarith)
    linarith
  rw [show 1 - 2 * s + a - a = 1 - 2 * s by ring, hzero (1 - 2 * s) (by linarith), sub_zero]
    at hcap
  -- The fivefold gap `(I_l, I_u)` holds `v`.
  have hgap := T3.gap_of_fill hP (d := 1) (k := 5) (h := 1) (ρ := 0) (by linarith)
    (fun lo hi h₁ h₂ => (hfill lo hi h₁ h₂).mono fun n hn z _ => hn z)
    (Eventually.of_forall fun _ _ => Subsingleton.elim _ _)
  have hgap' (lo hi : ℝ) (h₁ : 1 - 5 * a - (b - a) - 6 * P (s - 2 * a) < lo)
      (h₂ : hi < 1 - 5 * a - 4 * (b - a) + 6 * P (s - 2 * a)) :=
    hgap lo hi (by push_cast; linarith) (by push_cast; linarith)
  have hv0 : 0 ≤ 1 - 2 * s + a := by linarith
  rcases le_or_gt (s - a) (1 - 5 * a - 4 * (b - a) + 6 * P (s - 2 * a)) with hIu | hIu
  · -- The gap reaches `s - a`, so the shell above `v` is empty.
    have hflat := T3.profile_eq_of_gap hP hv0 (show 1 - 2 * s + a ≤ s - a by linarith)
      fun lo hi h₁ h₂ => hgap' lo hi (by linarith) (by linarith)
    linarith
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = 1 - 5 * a - 4 * (b - a) + 6 * P (s - 2 * a) := ⟨_, rfl⟩
  rw [← hI] at hIu
  have hflat := T3.profile_eq_of_gap hP hv0 (show 1 - 2 * s + a ≤ I by linarith)
    fun lo hi h₁ h₂ => hgap' lo hi (by linarith) (by linarith)
  have h3m : 3 * P s ≤ 2 * a + 2 * P (s - 2 * a) + (P (s - a) - P I) := by linarith
  -- No member `3x + o` has `o/n` strictly between `L` and `T`.
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 8 * (b - a) - 8 * P (s - 2 * a) - (1 - 13 * s / 6) -
      11 * (s / 3 - a) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (1 - 13 * s / 6) + 5 * (s / 3 - a) - 4 * P (s - 2 * a) :=
    ⟨_, rfl⟩
  have hband (lo hi : ℝ) (hlo : L < lo) (hhi : hi < T) : ∀ᶠ n in U, ∀ o : ℕ,
      3 * leastPositive (S n) + o ∈ S n → lo * n ≤ o → (o : ℝ) ≤ hi * n → False := by
    classical
    by_contra hcon
    have hev : ∀ᶠ n in U, ∃ o : ℕ, 3 * leastPositive (S n) + o ∈ S n ∧ lo * n ≤ o ∧
        (o : ℝ) ≤ hi * n := by
      filter_upwards [Ultrafilter.eventually_not.mpr hcon] with n hn
      by_contra hno
      exact hn fun o h₁ h₂ h₃ => hno ⟨o, h₁, h₂, h₃⟩
    have hchoice (n : ℕ) : ∃ o : ℕ, (∃ o : ℕ, 3 * leastPositive (S n) + o ∈ S n ∧ lo * n ≤ o ∧
        (o : ℝ) ≤ hi * n) → 3 * leastPositive (S n) + o ∈ S n ∧ lo * n ≤ o ∧
        (o : ℝ) ≤ hi * n := by
      by_cases h : ∃ o : ℕ, 3 * leastPositive (S n) + o ∈ S n ∧ lo * n ≤ o ∧ (o : ℝ) ≤ hi * n
      · exact ⟨h.choose, fun _ => h.choose_spec⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose o ho using hchoice
    replace ho := hev.mono ho
    obtain ⟨γ, hγlo, hγhi, hγ⟩ := Shared.boundedTendsto U (fun n => (o n : ℝ) / n) lo hi (by
      filter_upwards [ho, hP.le_atTop (eventually_gt_atTop 0)] with n hn hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      exact ⟨(le_div_iff₀ hn').mpr hn.2.1, (div_le_iff₀ hn').mpr hn.2.2⟩)
    have hg : Tendsto (fun n => ((3 * leastPositive (S n) + o n : ℕ) : ℝ) / n) U
        (𝓝 (3 * a + γ)) := by
      refine ((hP.scale.const_mul 3).add hγ).congr fun n => ?_
      push_cast
      ring
    have hrefl := T3.shell_le_of_reflect_mem hP (y := fun n => 3 * leastPositive (S n) + o n)
      (s := s - a) (δ := s - a - I) (ho.mono fun n hn => hn.1) hg (by linarith) (by linarith)
    rw [sub_sub_cancel] at hrefl
    have hmx : max (s - a - (1 - (3 * a + γ)) / 2) ((1 - (3 * a + γ)) / 2 - (s - a) + (s - a - I))
        ≤ 3 * (s / 4) - 2 * a - 2 * P (s - 2 * a) := max_le (by linarith) (by linarith)
    linarith
  -- The members `3x` and `2x + y` lie outside the band, so `0 ≤ L` and `T ≤ w`.
  have hL0 : 0 ≤ L := by
    by_contra! hL0
    obtain ⟨n, hn, hxS, hn0⟩ := ((hband (L / 2) (T / 2) (by linarith) (by linarith)).and
      (hxP.mem.and (hP.le_atTop (eventually_gt_atTop 0)))).exists
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    refine hn 0 ?_ (by push_cast; nlinarith) (by push_cast; nlinarith)
    rw [add_zero, show 3 * leastPositive (S n) = leastPositive (S n) +
      (leastPositive (S n) + leastPositive (S n)) by ring]
    exact (S n).add_mem hxS ((S n).add_mem hxS hxS)
  have hTw : T ≤ b - a := by
    by_contra! hTw
    have hwin := hwLim.eventually (Ioo_mem_nhds (show (L + (b - a)) / 2 < b - a by linarith)
      (show b - a < (b - a + T) / 2 by linarith))
    obtain ⟨n, hn, hw, hy, hxS, hn0⟩ := ((hband ((L + (b - a)) / 2) ((b - a + T) / 2)
      (by linarith) (by linarith)).and (hwin.and (hyev.and (hxP.mem.and
      (hP.le_atTop (eventually_gt_atTop 0)))))).exists
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hxy := (Finset.mem_Icc.mp (hy.2 hy.1)).1
    refine hn (y n - leastPositive (S n)) ?_ ((le_div_iff₀ hn').mp hw.1.le)
      ((div_le_iff₀ hn').mp hw.2.le)
    rw [show 3 * leastPositive (S n) + (y n - leastPositive (S n)) =
      y n + (leastPositive (S n) + leastPositive (S n)) by omega]
    exact (S n).add_mem (mem_prefixMembers.mp hy.1).2 ((S n).add_mem hxS hxS)
  -- The pairing count inside the band.
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (1 / 1000) ((T - L) / 4) := ⟨_, rfl⟩
  have hη₁ : η ≤ 1 / 1000 := hη ▸ min_le_left _ _
  have hη₂ : η ≤ (T - L) / 4 := hη ▸ min_le_right _ _
  have hη₀ : 0 < η := hη ▸ lt_min (by norm_num) (by linarith)
  have hpair := T3.profile_le_of_band hP ha (c := s - 2 * a) (lo := L + η) (hi := T - η)
    (by linarith) (by linarith) (by linarith) hwLim (hyev.mono fun n hn => hn.2)
    (hband (L + η) (T - η) (by linarith) (by linarith))
  linarith

/-- **Row 18 on the upper fifths**. On multiples of 210 with `s ∈ [3/7, 4/9]`, a standing
profile of scale `11s/40 ≤ a ≤ (9s - 2)/14` has `P(s) ≤ s/4`. -/
theorem profile_le_upperFifths {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (hlo : 3 / 7 ≤ s)
    (hhi : s ≤ 4 / 9) (has : 11 * s / 40 ≤ a) (haE : a ≤ (9 * s - 2) / 14) : P s ≤ s / 4 := by
  rcases le_or_gt ((4 - 3 * s) / 20) a with hA | hA
  · exact profile_le_pureShell hP h210 hlo hhi hA (by linarith)
  by_contra! hR
  have ha : 0 < a := by linarith
  have hzero (z : ℝ) (hz : z ≤ a) : P z = 0 :=
    profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale z hz
  obtain ⟨hV, hU⟩ := mixedCaps_le hP h210 (by linarith) hhi hR (by linarith) (by linarith)
  have h3 := hzero (s - 2 * a - a) (by linarith)
  have hp : s / 3 - a < P (s - 2 * a) := by linarith
  -- The donor's Lev block.
  have hc0 : 0 ≤ s - 2 * a := by linarith
  obtain ⟨d, j, ρ, y, b, hd, hj, hab, hbc, hPb, hwLo, hwHi, hyLim, hwLim, hyev, hfill⟩ :=
    T3.prefixLevBlock_mem hP hc0 (by linarith)
  have hdj : d * j ≤ 2 := by
    by_contra! h
    have h' : (3 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ P (s - 2 * a) by linarith)]
  have hit (k : ℕ) (hk : 2 * j ≤ k) (hlat : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ)
      (hL : (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P (s - 2 * a) < 1)
      (hU : 1 < (k : ℝ) * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * P (s - 2 * a)) :
      False := by
    obtain ⟨n, hn, hnS, hnl⟩ := ((hfill k hk 1 1 hL hU).and (hP.omits.and hlat)).exists
    exact hnS (hn n hnl (by simp) (by simp))
  have hd2 : d ≤ 2 := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj2 : j ≤ 2 := (Nat.le_mul_of_pos_left j hd).trans hdj
  have h1lat (k : ℕ) (ρ' : ZMod 1) : ∀ᶠ n : ℕ in U, (n : ZMod 1) = k * ρ' :=
    Eventually.of_forall fun _ => Subsingleton.elim _ _
  interval_cases d <;> interval_cases j <;> (try omega) <;> norm_num at hwLo hwHi
  · -- Type `(1, 1)`: the sevenfold interval holds the target.
    exact hit 7 (by norm_num) (h1lat 7 ρ) (by push_cast; linarith) (by push_cast; linarith)
  · -- Type `(1, 2)`.
    rcases le_or_gt a (1 - 2 * s) with h12 | h12
    · exact hit 7 (by norm_num) (h1lat 7 ρ) (by push_cast; linarith) (by push_cast; linarith)
    have hU6 : 6 * a + 2 * (b - a) + 6 * P (s - 2 * a) ≤ 1 := by
      by_contra! h
      exact hit 6 (by norm_num) (h1lat 6 ρ) (by push_cast; linarith) (by push_cast; linarith)
    have hL7 : 1 ≤ 7 * a + 4 * (b - a) - 6 * P (s - 2 * a) := by
      by_contra! h
      exact hit 7 (by norm_num) (h1lat 7 ρ) (by push_cast; linarith) (by push_cast; linarith)
    rcases le_or_gt a (3 * s / 10) with h310 | h310
    · -- The sixfold short donor.
      rcases sixfold_le hP h210 ha (c := s - 2 * a) (b := b) (y := y) (by linarith) hbc
          (by linarith) (by linarith) (by linarith) hwLim
          (hyev.mono fun n hn => ⟨hn.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2⟩) with h | h
      · linarith
      · rcases min_cases (3 * P (s - 2 * a)) (P (s - 2 * a) + (b - a)) with
          ⟨hmn, -⟩ | ⟨hmn, -⟩ <;> rw [hmn] at h <;> linarith
    exact oneTwo_false hP h210 hhi hR h310 h12 hA hV hU hbc hwLo hwLim
      (hyev.mono fun n hn => ⟨hn.1, hn.2.2.2.2⟩) fun lo hi h₁ h₂ =>
        (hfill 5 (by norm_num) lo hi (by push_cast; linarith) (by push_cast; linarith)).mono
          fun n hn z h₃ h₄ => hn z (Subsingleton.elim _ _) h₃ h₄
  · -- Type `(2, 1)`.
    exact twoOne_false hP h210 (by linarith) hhi hR has haE hV hU hbc hwLo
      (hyev.mono fun n hn => (mem_prefixMembers.mp hn.1).2) hyLim fun k hk lo hi h₁ h₂ =>
        hfill k (by omega) lo hi (by push_cast; linarith) (by push_cast; linarith)

end Erdos361.Row18
