module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.Trim
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row1.Receiver
import Erdos361.UpperBound.Rows.Row1.TwoWindows
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 1: the terminal donor from `33/400` to `22/245`

Put `s = 79/280`,
`B = 1/20`, `p = B - a/2` and `g = 4 (s - a - B)/3`, and suppose `P(s) > B` at a scale
`a ∈ [33/400, 22/245]`.

- The two-window bound at the period `x` and the cutoffs `s - a` and `s` gives
  `P(s) - P(s - 2a) ≤ a/2`, so the donor `S ∩ [1, (s - 2a) n]` has mass `μ > p`.
- Its greatest member has a scale `b ≤ s - 2a`, and the actual generator `x + max` has scale
  `a + b < 1/5`, so `a + b < g` (`period_lt`).
- Its difference step `d` and Lev parameter `j` satisfy `d j μ ≤ b - a < g - 2a < 4 p`. Above `67/770`,
  `(d, j)` is `(1, 1)`, `(1, 2)` or `(2, 1)`. With `h = 11`, `11` and `10` copies, the Lev
  interval contains the target. Below `67/770` there are also types `(1, 3)`
  and `(3, 1)`. The former gives a tenfold hit, and the latter bounds the prefix by
  excluding receivers in each of the three classes.

The type `(2, 1)` has a tenfold right endpoint at least `10 (a + 2 μ)`, which
exceeds `10 (a + 2 p) = 1` by the strict excess `μ > p`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row1

open Shared

/-- The excluded actual period and receiver gaps bound the terminal donor range. -/
theorem scaled_donor_receivers : ScaledPrefixBound 420 (79 / 280) (1 / 20) (33 / 400) (22 / 245) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hS _ haLo haHi hex => ?_
  classical
  have h420 : ∀ᶠ n in U, 420 ∣ n := hS.mono fun _ h => h.1
  have hpos : ∀ᶠ n in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hx : ∀ᶠ n in U, leastPositive (S n) ∈ S n := Eventually.of_forall fun n =>
    leastPositive_mem (S n)
  -- The top pair of the period `x` costs at most `a/2`.
  have hw := windowMass_pair_le_half (u := 79 / 280 - a) (v := 79 / 280) hP h420 hex
    (by linarith) (by norm_num) (by linarith) (leastPositive_actualPeriod hP (by linarith))
    (by linarith) (by linarith) (by linarith) (by linarith)
  unfold windowMass at hw
  rw [show (79 : ℝ) / 280 - a - a = 79 / 280 - 2 * a by ring] at hw
  set c := 79 / 280 - 2 * a with hc
  have hμ : 1 / 20 - a / 2 < P c := by linarith
  have hm : 0 < P c := by linarith
  -- The donor and its greatest member.
  obtain ⟨y, b, hab, hbc, -, hbLim, hwLim, hblock⟩ := exists_prefixTop hP (by linarith) hm
  let E (n : ℕ) := ⌊c * n⌋₊
  let X (n : ℕ) := prefixMembers (S n) (E n)
  let x (n : ℕ) := leastPositive (S n)
  have hyS : ∀ᶠ n in U, y n ∈ S n := hblock.mono fun n h => (mem_prefixMembers.mp h.2.1).2
  -- The actual generator `x + max` has scale `a + b < g`.
  have hgen := period_lt hP h420 hex (by linarith)
    (isActualPeriod_add hx hyS hP.scale hbLim (by linarith)) (by linarith)
  have hwcap : b - a < 4 * (1 / 20 - a / 2) := by linarith
  -- The Lev block of the donor has `d j ≤ 3`.
  obtain ⟨d, j, ρ, hd, hj, -, -, hdata, hwLo, -, hnsmul, hends⟩ :=
    levLimitingBlock U X x y (P c) a (b - a) hP.le_atTop hblock (hP.tendsto c) hm hP.scale hwLim
  have hjd : d * j ≤ 3 := by
    by_contra! h
    have h' : (4 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' hm.le]
  have hd3 : d ≤ 3 := (Nat.le_mul_of_pos_right d hj).trans hjd
  have hj3 : j ≤ 3 := (Nat.le_mul_of_pos_left j hd).trans hjd
  -- A Lev interval whose limiting endpoints straddle `1` in the class of the target hits it.
  have hhit (k : ℕ) (hk : 2 * j ≤ k) (hρ : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ)
      (hlo : (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P c < 1)
      (hhi : 1 < (k : ℝ) * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * P c) :
      False := by
    let Γ (n : ℕ) := d * levEndpoint ((y n - x n) / d) (X n).card
    have hLo := (hends k).1.eventually (gt_mem_nhds hlo)
    have hHi := (hends k).2.eventually (lt_mem_nhds hhi)
    have hEv := ((((hpos.and hP.omits).and hρ).and (hnsmul k hk)).and hLo).and hHi
    obtain ⟨n, ⟨⟨⟨⟨⟨hn, hnS⟩, hnr⟩, hnb⟩, hnlower⟩, hnupper⟩⟩ := hEv.exists
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hL : ((k * x n + Γ n : ℕ) : ℝ) / n < 1 := hnlower
    have hZ : 1 < ((k * y n : ℕ) : ℝ) / n - (Γ n : ℝ) / n := hnupper
    rw [div_lt_iff₀ hn', one_mul] at hL
    rw [← sub_div, lt_div_iff₀ hn', one_mul] at hZ
    have hL' : k * x n + Γ n ≤ n := by exact_mod_cast hL.le
    have hZ' : n + Γ n ≤ k * y n := by
      exact_mod_cast (show (n : ℝ) + Γ n ≤ ((k * y n : ℕ) : ℝ) by linarith)
    exact hnS (Anchors.mem_of_mem_nsmul (fun w hw => (mem_prefixMembers.mp hw).2)
      (hnb n hnr hL' hZ'))
  interval_cases d <;> interval_cases j
  · -- Type `(1, 1)` with eleven copies; left gap `1/490` at `22/245`.
    norm_num at hwLo
    exact hhit 11 (by norm_num) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
      (by norm_num; linarith) (by norm_num; linarith)
  · -- Type `(1, 2)` with eleven copies; left gap `1/490` at `22/245`.
    norm_num at hwLo
    exact hhit 11 (by norm_num) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
      (by norm_num; linarith) (by norm_num; linarith)
  · -- Type `(1, 3)` with ten copies.
    norm_num at hwLo
    exact hhit 10 (by norm_num) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
      (by norm_num; linarith) (by norm_num; linarith)
  · -- Type `(2, 1)` with ten copies: the target is even, and `10 (a + 2 μ) > 1`.
    norm_num at hwLo
    have hρ : ∀ᶠ n : ℕ in U, (n : ZMod 2) = (10 : ℕ) * ρ := by
      filter_upwards [h420] with n hn
      rw [show ((10 : ℕ) : ZMod 2) = 0 by decide, zero_mul, ZMod.natCast_eq_zero_iff]
      exact (show 2 ∣ 420 by norm_num).trans hn
    exact hhit 10 (by norm_num) hρ (by norm_num; linarith) (by norm_num; linarith)
  · omega
  · omega
  · -- Type `(3, 1)`. The ninefold word yields receiver holes on the zero class.
    norm_num at hwLo
    have haN : a ≤ 67 / 770 := by linarith
    have htarget : ∀ᶠ n : ℕ in U, (n : ZMod 3) = 0 := h420.mono fun n hn =>
      (ZMod.natCast_eq_zero_iff n 3).mpr ((show 3 ∣ 420 by norm_num).trans hn)
    by_cases hr : ρ = 0
    · exact hhit 10 (by norm_num) (by simpa only [hr, mul_zero] using htarget)
        (by norm_num; linarith) (by norm_num; linarith)
    let Γ (n : ℕ) := 3 * levEndpoint ((y n - x n) / 3) (X n).card
    have hpure : ∀ᶠ n in U, ∀ z ∈ S n, 0 < z → (z : ℝ) ≤ (27 / 250 : ℝ) * n →
        (z : ZMod 3) = ρ := by
      filter_upwards [hdata, hblock] with n hn hX
      intro z hzS hz0 hzhi
      have hcut : z ≤ E n := Nat.le_floor (hzhi.trans
        (mul_le_mul_of_nonneg_right (show (27 / 250 : ℝ) ≤ c by linarith) (Nat.cast_nonneg n)))
      have hzX : z ∈ X n := mem_prefixMembers.mpr ⟨⟨hz0, hcut⟩, hzS⟩
      have hzmin : x n ≤ z := (Finset.mem_Icc.mp (hX.2.2 hzX)).1
      have hdvd : 3 ∣ z - x n := by
        rw [← hn.1]
        exact Finset.gcd_dvd hzX
      have hc' := (ZMod.natCast_eq_zero_iff (z - x n) 3).mpr hdvd
      rw [Nat.cast_sub hzmin, hn.2.2, sub_eq_zero] at hc'
      exact hc'
    refine (not_lt_of_ge (stepThree_receivers (D := fun h n => h * x n + Γ n)
      (E := fun h n => ((h * y n : ℕ) : ℝ) - Γ n) hP htarget haLo haN hr
      (by linarith) hgen.le (by simpa only [hc] using hμ) ?_ ?_ ?_ hpure)) hex
    · intro h
      rw [← hc]
      convert (hends h).1 using 2
      simp only [Nat.cast_ofNat]
      ring
    · intro h
      rw [← hc]
      convert (hends h).2 using 2
      · simp only [Γ, sub_div]
      · norm_num
        ring
    · intro h hh
      filter_upwards [hnsmul h (by simpa using hh)] with n hn
      intro w hw hWL hWR
      have hWR' : w + Γ n ≤ h * y n := by
        exact_mod_cast (show (w : ℝ) + Γ n ≤ ((h * y n : ℕ) : ℝ) by linarith)
      exact Anchors.mem_of_mem_nsmul (fun z hz => (mem_prefixMembers.mp hz).2)
        (hn w hw hWL hWR')
  · omega
  · omega

/-- The terminal donor bound beginning at the period exclusion crossover. -/
theorem scaled_donor_extended : ScaledPrefixBound 420 (79 / 280) (1 / 20) (67 / 770) (22 / 245) :=
  scaled_donor_receivers.mono le_rfl (by norm_num) le_rfl

/-- The terminal donor bound on range 7. -/
theorem scaled_donor : ScaledPrefixBound 420 (79 / 280) (1 / 20) (89 / 1000) (22 / 245) :=
  scaled_donor_extended.mono le_rfl (by norm_num) le_rfl

end Erdos361.Row1
