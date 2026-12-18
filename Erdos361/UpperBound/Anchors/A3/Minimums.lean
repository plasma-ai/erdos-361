module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.Reflect
import Erdos361.UpperBound.Rows.T7.FourfoldFill
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Anchor A3 for least scales between one seventh and one sixth

On multiples of 420 with `1/7 ≤ a ≤ 1/6`, suppose `P(23/60) > 1/12`, and put
`t = min(s, (1 + a)/3)`.

- The top triple at `t` is unsaturated (`T7.topTriple_le`): otherwise every member through `t`
  has a label in a support `A` with `3 |A| = e + 1`, four labels reach the target by Kneser, and
  the physical fourfold filling represents the target, since `P(t) > (t - a)/3` and
  `8 a + 4 t ≤ 3 ≤ 8 t + 4 a` (lines 12–23).
- So the donor through `s - a` has mass `p > p₀ = B - a/3 - (s - t)` and span below `3 p₀`,
  leaving the Lev types `(2, 1)`, `(1, 2)` and `(1, 1)`. Their fifth and sixth blocks straddle
  the target, except `(1, 1)` for `a ≥ 11/68` (lines 25–37).
- There the reflected fourfold block leaves a gap of length `4 p`. Either it lies in the top
  window, or the top window lies in `[1 - 2 a - s, s]`, where reflection through
  `(n - 2 x_n)/2` halves the mass (lines 39–49). -/

@[expose] public section

open Filter Topology

namespace Erdos361.A3

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **The reflected unit block.** If the members eventually fill every integer between `A n`
and `Z n`, with scales `0 ≤ α < ζ`, then no member has a scale strictly between `1 - ζ` and
`1 - α`, so `P(1 - α) = P(1 - ζ)`. -/
theorem profile_eq_of_reflectedBlock (hP : StandingProfile U S P a) {A Z : ℕ → ℝ} {α ζ : ℝ}
    (hA : Tendsto (fun n => A n / n) U (𝓝 α)) (hZ : Tendsto (fun n => Z n / n) U (𝓝 ζ))
    (hα : 0 ≤ α) (hαζ : α < ζ)
    (hfill : ∀ᶠ n in U, ∀ z : ℕ, A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n) :
    P (1 - α) = P (1 - ζ) := by
  have hl := hP.le_atTop
  have hgap := (exclusion U S P (1 - ζ) (1 - α) hP.toIsProfile hP.omits fun z ξ h₁ h₂ hz hξ => by
    have hn1 := tendsto_natCast_div_self hl
    have hrefl : Tendsto (fun n : ℕ => (n : ℝ) / n - (z n : ℝ) / n) U (𝓝 (1 - ξ)) := hn1.sub hξ
    filter_upwards [hz, hfill, hξ.eventually (gt_mem_nhds (show ξ < 1 by linarith)),
      (hrefl.sub hA).eventually (lt_mem_nhds (show 0 < 1 - ξ - α by linarith)),
      (hZ.sub hrefl).eventually (lt_mem_nhds (show 0 < ζ - (1 - ξ) by linarith)),
      hl (eventually_gt_atTop 0)] with n hzn hfn hlt hlo hhi hpos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
    have hzle : z n ≤ n := by
      have := (div_lt_iff₀ hn').mp hlt
      rw [one_mul] at this
      exact_mod_cast this.le
    have hcast : ((n - z n : ℕ) : ℝ) = n - z n := Nat.cast_sub hzle
    have hmem := hfn (n - z n) (by
        rw [hcast]
        have hq : ((n : ℝ) - z n - A n) / n = (n : ℝ) / n - (z n : ℝ) / n - A n / n := by ring
        have := (lt_div_iff₀ hn').mp (hq ▸ hlo)
        linarith)
      (by
        rw [hcast]
        have hq : (Z n - ((n : ℝ) - z n)) / n = Z n / n - ((n : ℝ) / n - (z n : ℝ) / n) := by
          ring
        have := (lt_div_iff₀ hn').mp (hq ▸ hhi)
        linarith)
    have := (S n).add_mem hzn hmem
    rwa [Nat.add_sub_cancel' hzle] at this).2
  set L := 1 - ζ
  set R := 1 - α
  have hLR : L < R := by simp only [L, R]; linarith
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (profile_monotone hP.toIsProfile hLR.le)
  set δ := min (ε / 2) ((R - L) / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ' : δ ≤ ε / 2 := min_le_left _ _
  have hδ'' : δ ≤ (R - L) / 4 := min_le_right _ _
  have h₁ := profile_sub_le hP.toIsProfile (show R - δ ≤ R by linarith)
  have h₂ := profile_sub_le hP.toIsProfile (show L ≤ L + δ by linarith)
  have h₃ := hgap (R - δ) (L + δ) (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

/-- **Reflection through `(n - 2 x_n)/2`.** Since `2 x_n` is a member and `n` is not, members
`z` and `n - 2 x_n - z` exclude each other. So for `0 < r < s` with `r + s = 1 - 2 a`,
`2 (P(s) - P(r)) ≤ s - r`. -/
theorem two_mul_profile_sub_le (hP : StandingProfile U S P a) (ha : 0 < a) {r s : ℝ}
    (hr : 0 < r) (hrs : r < s) (hsum : r + s = 1 - 2 * a) : 2 * (P s - P r) ≤ s - r := by
  classical
  have hl := hP.le_atTop
  have hs : 0 ≤ s := by linarith
  have hfloor (c : ℝ) (hc : 0 ≤ c) : Tendsto (fun n : ℕ => (⌊c * n⌋₊ : ℝ) / n) U (𝓝 c) :=
    ((tendsto_nat_floor_mul_div_atTop hc).comp tendsto_natCast_atTop_atTop).mono_left hl
  have hzero (c : ℝ) : Tendsto (fun n : ℕ => c / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat c).mono_left hl
  let X (n : ℕ) := (Finset.Ioc ⌊r * n⌋₊ ⌊s * n⌋₊).filter (· ∈ S n)
  have hX : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P s - P r)) := by
    refine ((hP.tendsto s).sub (hP.tendsto r)).congr fun n => ?_
    simp only [prefixDensity]
    rw [semigroupPrefixCard_eq_add (S n) (Nat.floor_le_floor (mul_le_mul_of_nonneg_right
      hrs.le (Nat.cast_nonneg n)))]
    push_cast
    ring
  have hN : Tendsto (fun n => ((n - 2 * leastPositive (S n) : ℕ) : ℝ) / n) U
      (𝓝 (1 - 2 * a)) := by
    refine ((tendsto_natCast_div_self hl).sub (hP.scale.const_mul 2)).congr' ?_
    filter_upwards [hP.scale.eventually (gt_mem_nhds (show a < 1 / 2 by linarith)),
      hl (eventually_gt_atTop 0)] with n hn hpos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
    have h2x : 2 * leastPositive (S n) ≤ n := by
      have := (div_lt_iff₀ hn').mp hn
      have : (2 * leastPositive (S n) : ℝ) ≤ n := by linarith
      exact_mod_cast this
    rw [Nat.cast_sub h2x]
    push_cast
    ring
  have hu : Tendsto (fun n : ℕ => ((⌊r * n⌋₊ + 1 : ℕ) : ℝ) / n) U (𝓝 r) := by
    have := (hfloor r hr.le).add (hzero 1)
    rw [add_zero] at this
    refine this.congr fun n => ?_
    push_cast
    ring
  have h := mass_le_of_reflect (e := 1) hl (S := S) (A := X)
    (N := fun n => n - 2 * leastPositive (S n)) (u := fun n => ⌊r * n⌋₊ + 1)
    (v := fun n => ⌊s * n⌋₊) one_pos hX hN hu (hfloor s hs) (by
      have hxS := (leastPositive_actualPeriod hP ha).mem
      filter_upwards [hxS, hP.omits, ((hfloor s hs).sub (hfloor r hr.le)).eventually
          (lt_mem_nhds (show 0 < s - r by linarith)),
        (hN.sub (hfloor s hs)).eventually (lt_mem_nhds (show 0 < 1 - 2 * a - s by linarith)),
        hl (eventually_gt_atTop 0)] with n hx homit hrs' hsN hpos
      have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
      have h2x : 2 * leastPositive (S n) ≤ n := by
        by_contra! h
        rw [Nat.sub_eq_zero_of_le h.le] at hsN
        simp only [Nat.cast_zero, zero_div] at hsN
        have : (0 : ℝ) ≤ (⌊s * n⌋₊ : ℝ) / n := by positivity
        linarith
      refine ⟨fun hmem => homit ?_, ?_, ?_, 0, Subsingleton.elim _ _, fun z hz => ?_⟩
      · have := (S n).add_mem hmem ((S n).add_mem hx hx)
        rwa [← two_mul, Nat.sub_add_cancel h2x] at this
      · have := (div_lt_div_iff_of_pos_right hn').mp (by linarith : (⌊r * n⌋₊ : ℝ) / n <
          (⌊s * n⌋₊ : ℝ) / n)
        have h' : (⌊r * n⌋₊ : ℝ) + 1 ≤ ⌊s * n⌋₊ := by
          have := Nat.cast_lt.mp this
          exact_mod_cast this
        exact_mod_cast h'
      · have := (div_lt_div_iff_of_pos_right hn').mp (by linarith :
          (⌊s * n⌋₊ : ℝ) / n < ((n - 2 * leastPositive (S n) : ℕ) : ℝ) / n)
        exact_mod_cast this.le
      · obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
        obtain ⟨h₁, h₂⟩ := Finset.mem_Ioc.mp hzI
        exact ⟨hzS, h₁, h₂, Subsingleton.elim _ _⟩)
  have hmin : min r (1 - 2 * a - s) = r := by rw [show 1 - 2 * a - s = r by linarith, min_self]
  have hmax : max s (1 - 2 * a - r) = s := by rw [show 1 - 2 * a - r = s by linarith, max_self]
  rw [hmin, hmax] at h
  push_cast at h
  linarith

/-- **Anchor A3 between one seventh and one sixth.** On multiples of 420 with
`1/7 ≤ a ≤ 1/6`, `P(23/60) ≤ 1/12`. -/
theorem twentyThreeSixtieths_le_of_seventh (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha₀ : 1 / 7 ≤ a) (ha₁ : a ≤ 1 / 6) :
    P (23 / 60) ≤ 1 / 12 := by
  by_contra! hgt
  have ha : 0 < a := by linarith
  have hP' := hP.toIsProfile
  have hy := leastPositive_actualPeriod hP ha
  -- The top triple at `t = min(s, (1 + a)/3)` is unsaturated, so the donor through `s - a`
  -- carries more than `p₀`.
  have hdonor : (a ≤ 3 / 20 ∧ 1 / 30 < P (23 / 60 - a)) ∨
      (3 / 20 ≤ a ∧ 1 / 12 - a / 3 < P (23 / 60 - a)) := by
    rcases le_total a (3 / 20) with h | h
    · have hsite := profile_sub_le hP' (show (1 + a) / 3 ≤ 23 / 60 by linarith)
      have hZ := T7.topTriple_le hP h420 hy (t := (1 + a) / 3) (by linarith) (by linarith)
        (by linarith) (by linarith)
      rw [windowMass] at hZ
      have := profile_monotone hP' (show (1 + a) / 3 - a ≤ 23 / 60 - a by linarith)
      exact Or.inl ⟨h, by linarith⟩
    · have hZ := T7.topTriple_le hP h420 hy (t := 23 / 60) (by linarith) (by linarith)
        (by linarith) (by linarith)
      rw [windowMass] at hZ
      exact Or.inr ⟨h, by linarith⟩
  set p := P (23 / 60 - a) with hpdef
  have hp0 : 0 < p := by rcases hdonor with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
  obtain ⟨w, d, j, ρ, -, hwt, hd, hj, hlow, hup, -, hblock⟩ :=
    shortDonor_levBlock hP (t := 23 / 60 - a) (by linarith) hp0
  -- The span is below `3 p`, leaving the Lev types `(1, 1)`, `(1, 2)` and `(2, 1)`.
  have hdj : d * j < 3 := by
    have : ((d * j : ℕ) : ℝ) < 3 := by
      push_cast
      by_contra! h
      rcases hdonor with ⟨-, h'⟩ | ⟨-, h'⟩ <;> nlinarith [mul_le_mul_of_nonneg_right h hp0.le]
    exact_mod_cast this
  have hd2 : d ≤ 2 := le_trans (Nat.le_mul_of_pos_right d hj) (by omega)
  have hj2 : j ≤ 2 := le_trans (Nat.le_mul_of_pos_left j hd) (by omega)
  have hn2 : ∀ᶠ n : ℕ in U, (n : ZMod 2) = 0 :=
    h420.mono fun n hn => (ZMod.natCast_eq_zero_iff n 2).mpr (Nat.dvd_trans (by norm_num) hn)
  -- The block at arity `h`, with the target in its class.
  have hstr (h : ℕ) (hh : 2 * j ≤ h) (hres : ∀ᶠ n : ℕ in U, (n : ZMod d) = h * ρ) :
      1 ≤ h * a + 2 * j * w - j * (j + 1) * d * p ∨
        h * a + (h - 2 * j) * w + j * (j + 1) * d * p ≤ 1 := by
    obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock h hh
    exact one_le_or_le_one_of_block hP hres hA hZ hfill
  interval_cases d <;> interval_cases j <;> try omega
  · -- `(d, j) = (1, 1)`: the fifth and sixth blocks force `p ≤ (8 a - 1)/10`.
    have h5 := hstr 5 (by norm_num) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    have h6 := hstr 6 (by norm_num) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    norm_num at hlow hup h5 h6
    have h5' : 5 * a + 3 * w + 2 * p ≤ 1 := by
      rcases hdonor with ⟨-, h'⟩ | ⟨-, h'⟩ <;> rcases h5 with h5 | h5 <;> linarith
    have h6' : 1 ≤ 6 * a + 2 * w - 2 * p := by
      rcases hdonor with ⟨-, h'⟩ | ⟨-, h'⟩ <;> rcases h6 with h6 | h6 <;> linarith
    obtain ⟨-, hp₀⟩ : 3 / 20 ≤ a ∧ 1 / 12 - a / 3 < p := by
      rcases hdonor with ⟨-, h'⟩ | h
      · exfalso
        linarith
      · exact h
    -- The reflected fourfold block leaves a gap of length `4 p` below `1 - α`.
    obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 4 (by norm_num)
    have hA' : Tendsto (fun n => A n / n) U (𝓝 (4 * a + 2 * w - 2 * p)) := by
      convert hA using 2
      push_cast
      ring
    have hZ' : Tendsto (fun n => Z n / n) U (𝓝 (4 * a + 2 * w + 2 * p)) := by
      convert hZ using 2
      push_cast
      ring
    have hgap := profile_eq_of_reflectedBlock hP hA' hZ' (by linarith) (by linarith)
      (hfill.mono fun _ hn z => hn z (Subsingleton.elim _ _))
    rcases le_total (23 / 60 - a) (1 - (4 * a + 2 * w + 2 * p)) with hH | hH
    · -- The gap lies in the top window, which then carries at most `a - 4 p`.
      have h₁ := profile_sub_le hP' (show 1 - (4 * a + 2 * w - 2 * p) ≤ 23 / 60 by linarith)
      have h₂ : P (1 - (4 * a + 2 * w + 2 * p)) - p ≤
          1 - (4 * a + 2 * w + 2 * p) - (23 / 60 - a) := profile_sub_le hP' hH
      linarith
    · -- The top window lies in `[1 - 2 a - s, s]`, where reflection halves the mass.
      have hr := two_mul_profile_sub_le hP ha (r := 1 - 2 * a - 23 / 60) (s := 23 / 60)
        (by linarith) (by linarith) (by ring)
      have h₁ : P (1 - (4 * a + 2 * w + 2 * p)) ≤ p := profile_monotone hP' hH
      have h₂ := profile_monotone hP'
        (show 1 - 2 * a - 23 / 60 ≤ 1 - (4 * a + 2 * w - 2 * p) by linarith)
      linarith
  · -- `(d, j) = (1, 2)`: the fifth and sixth blocks force `14 a + 30 p ≤ 3`.
    have h5 := hstr 5 (by norm_num) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    have h6 := hstr 6 (by norm_num) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    norm_num at hlow hup h5 h6
    rcases hdonor with ⟨-, h'⟩ | ⟨-, h'⟩ <;> rcases h5 with h5 | h5 <;>
      rcases h6 with h6 | h6 <;> linarith
  · -- `(d, j) = (2, 1)`: the sixth block reaches the even target.
    have h6 := hstr 6 (by norm_num) (hn2.mono fun n hn => by
      rw [hn, show ((6 : ℕ) : ZMod 2) = 0 by decide, zero_mul])
    norm_num at hlow hup h6
    rcases hdonor with ⟨-, h'⟩ | ⟨-, h'⟩ <;> rcases h6 with h6 | h6 <;> linarith

end Erdos361.A3
