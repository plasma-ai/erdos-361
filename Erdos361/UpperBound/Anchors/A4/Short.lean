module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A5.Basic
import Erdos361.UpperBound.Anchors.A5.Donor
import Erdos361.UpperBound.Anchors.A5.Windows
import Erdos361.UpperBound.General.JoinPeriods
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Anchor A4 on `[37/280, 4/25]`

Above `37/280` the cutoff `(1 + 2a)/3` exceeds `u = 59/140`, so the pure triple at the period
`2 x_n` is taken at `u` itself. It gives the short donor `S_n ∩ [1, (u - 2a) n]` mass above
`p₀ = 1/10 - 2a/3` and span at most `u - 3a < 3 p₀`. The sevenfold block excludes the types
`(1,1)` and `(1,2)`, and the twofold block of `(2,1)` contains a forbidden period up to
`27/196`. From `27/196` the same triple bounds `P(u)` by `2a/3 + (u - 3a)₊`, and from `3/20` the
two windows of anchor A5 bound it. -/

@[expose] public section

open Filter Topology

namespace Erdos361.A4

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **The pure triple at `u`.** For `37/280 ≤ a ≤ u/2`, the period `2 x_n` gives
`P(u) - P(u - 2a) ≤ 2a/3`. -/
theorem entry_at_join (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₁ : 37 / 280 ≤ a) (ha₂ : a ≤ 59 / 280) :
    P (59 / 140) - P (59 / 140 - 2 * a) ≤ 2 * a / 3 :=
  pureTriple U S P a _ (2 * a) (59 / 140) hP h420
    (A5.doubleLeast_actualPeriod hP (by linarith)) (by linarith) (by linarith) (by linarith)

/-- **Members of an even block.** If the even integers between `A n` and `Z n` are members
and `A n / n → α < Y < ζ ← Z n / n` with `Y > 0`, then members of `S_n` have scale `Y`. -/
theorem exists_member_of_evenFill (hl : (U : Filter ℕ) ≤ atTop) {A Z : ℕ → ℝ} {α ζ Y : ℝ}
    (hA : Tendsto (fun n => A n / n) U (𝓝 α)) (hZ : Tendsto (fun n => Z n / n) U (𝓝 ζ))
    (hY : 0 < Y) (hαY : α < Y) (hYζ : Y < ζ)
    (hfill : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod 2) = 0 → A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n) :
    ∃ z : ℕ → ℕ, (∀ᶠ n in U, z n ∈ S n) ∧ Tendsto (fun n => (z n : ℝ) / n) U (𝓝 Y) := by
  -- The even integer `2 ⌊Y n / 2⌋`, between `Y n - 2` and `Y n`.
  set z : ℕ → ℕ := fun n => 2 * ⌊Y * n / 2⌋₊ with hzdef
  have hzle (n : ℕ) : (z n : ℝ) ≤ Y * n := by
    have := Nat.floor_le (show 0 ≤ Y * n / 2 by positivity)
    push_cast [hzdef]
    linarith
  have hzge (n : ℕ) : Y * n - 2 ≤ z n := by
    have := Nat.lt_floor_add_one (Y * n / 2)
    push_cast [hzdef]
    linarith
  have hpos : ∀ᶠ n : ℕ in U, (0 : ℝ) < n :=
    Eventually.mono (hl (eventually_gt_atTop 0)) fun n hn => by exact_mod_cast hn
  have hlim : Tendsto (fun n => (z n : ℝ) / n) U (𝓝 Y) := by
    have hinv : Tendsto (fun n : ℕ => (2 : ℝ) / n) U (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat 2).mono_left hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ => Y - 2 / n)
      (by simpa using tendsto_const_nhds.sub hinv) tendsto_const_nhds ?_ ?_
    · filter_upwards [hpos] with n hn
      rw [le_div_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne']
      exact hzge n
    · filter_upwards [hpos] with n hn
      rw [div_le_iff₀ hn]
      exact hzle n
  refine ⟨z, ?_, hlim⟩
  filter_upwards [hfill, hpos, hA.eventually (gt_mem_nhds (show α < (α + Y) / 2 by linarith)),
    hlim.eventually (lt_mem_nhds (show (α + Y) / 2 < Y by linarith)),
    hZ.eventually (lt_mem_nhds hYζ)] with n hn hn0 hAn hzn hZn
  rw [div_lt_iff₀ hn0] at hAn
  rw [lt_div_iff₀ hn0] at hzn hZn
  refine hn (z n) ?_ (by linarith) (by linarith [hzle n])
  rw [hzdef, Nat.cast_mul, ZMod.natCast_self, zero_mul]

/-- **The short donor.** On multiples of 420 with `37/280 ≤ a ≤ 27/196`, `P(59/140) ≤ 1/10`. -/
theorem profile_le_short (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₁ : 37 / 280 ≤ a) (ha₂ : a ≤ 27 / 196) : P (59 / 140) ≤ 1 / 10 := by
  by_contra! hB
  have hentry := entry_at_join hP h420 ha₁ (by linarith)
  set t : ℝ := 59 / 140 - 2 * a with ht
  have hp₀ : 0 < P t := by linarith
  obtain ⟨y, b, d, j, ρ, hab, hbt, -, hd, hj, hlo, hhi, -, -, -, -, hblock⟩ :=
    A5.prefixLevBlock hP (t := t) (by linarith) hp₀
  -- Packing: `d j p ≤ w ≤ u - 3a < 3 p₀ < 3 p`.
  have hdj : d * j ≤ 2 := by
    have h3 : ((d * j : ℕ) : ℝ) < 3 := by
      by_contra! h
      have := mul_le_mul_of_nonneg_right h hp₀.le
      push_cast at this
      linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h3)
  have hd2 : d ≤ 2 := le_trans (Nat.le_mul_of_pos_right d hj) hdj
  have hj2 : j ≤ 2 := le_trans (Nat.le_mul_of_pos_left j hd) hdj
  have hres : ∀ᶠ n : ℕ in U, (n : ZMod 1) = 7 * 0 := Eventually.of_forall fun _ =>
    Subsingleton.elim _ _
  interval_cases d <;> interval_cases j <;> simp only [Nat.reduceMul] at hdj <;> try omega
  · -- `(1,1)`: the sevenfold block straddles the target.
    obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 7 (by norm_num)
    have h7 := one_le_or_le_one_of_block hP hres hA hZ
      (hfill.mono fun n hn z _ => hn z (Subsingleton.elim _ _))
    push_cast at h7 hlo hhi
    rcases h7 with h7 | h7 <;> linarith
  · -- `(1,2)`: the same block.
    obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 7 (by norm_num)
    have h7 := one_le_or_le_one_of_block hP hres hA hZ
      (hfill.mono fun n hn z _ => hn z (Subsingleton.elim _ _))
    push_cast at h7 hlo hhi
    rcases h7 with h7 | h7 <;> linarith
  · -- `(2,1)`: the even block `2 D_n` contains members at the forbidden period `89/300`.
    obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 2 (by norm_num)
    push_cast at hA hZ hlo hhi
    obtain ⟨z, hz, hzY⟩ := exists_member_of_evenFill (Y := 89 / 300) hP.le_atTop hA hZ
      (by norm_num) (by linarith) (by linarith)
      (hfill.mono fun n hn z hz => hn z (by rw [hz, ZMod.natCast_self, zero_mul]))
    exact not_period_of_excess hP h420 hB hz hzY (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by linarith) (by norm_num)

/-- **The site estimate.** On `27/196 ≤ a ≤ 3/20`, `P(59/140) ≤ 2a/3 + (59/140 - 3a)₊ ≤ 1/10`. -/
theorem profile_le_site (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₁ : 27 / 196 ≤ a) (ha₂ : a ≤ 3 / 20) : P (59 / 140) ≤ 1 / 10 := by
  have hentry := entry_at_join hP h420 (by linarith) (by linarith)
  rcases le_total (59 / 140 - 2 * a) a with h | h
  · rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ h] at hentry
    linarith
  · have hsite := profile_sub_le hP.toIsProfile h
    rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl] at hsite
    linarith

/-- **Two windows.** On `3/20 ≤ a ≤ 4/25`, `P(59/140) ≤ 1/10`: anchor A5's two-window bound at
`σ = 59/140`, or below `59/392` at `σ = 14a/5` with the site bound. -/
theorem profile_le_twoWindows (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₁ : 3 / 20 ≤ a) (ha₂ : a ≤ 4 / 25) : P (59 / 140) ≤ 1 / 10 := by
  rcases le_total a (59 / 392) with h | h
  · have hw := (A5.twoWindows hP h420 (by linarith) (σ := 14 * a / 5) (by linarith)
      (by linarith) (by linarith) (by linarith)).1
    rw [max_eq_right (by linarith)] at hw
    have hsite := profile_sub_le hP.toIsProfile (show 14 * a / 5 ≤ 59 / 140 by linarith)
    linarith
  · have hw := (A5.twoWindows hP h420 (by linarith) (σ := 59 / 140) (by linarith)
      (by linarith) (by linarith) (by linarith)).1
    rcases le_total 0 (5 * (59 / 140 : ℝ) - 1 - 7 * a) with h' | h'
    · rw [max_eq_right h'] at hw
      linarith
    · rw [max_eq_left h'] at hw
      linarith

end Erdos361.A4
