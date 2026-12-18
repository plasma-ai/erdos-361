module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.Rows.T2.HalfPairLabels
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Row 1: the two-window bound

On multiples of
420, suppose `P(s) > B` with `2 (s - a) ≤ 9 B`. Take an actual period of scale `Y` and two
cutoffs `u ≤ v` with `2 (u + v) ≤ 1 + Y` and `s < 1 - 2 (u + v) + 3 Y`. Then the two last
windows carry at most `Y/2`.

An excess gives a saturated odd quotient (`saturatedWindowPair_profile`): an order `e ∤ 420`,
so `e ≥ 9`, and a half-word support `C` with `2 |C| + 1 = e` whose labels have tails from
`u + v - 3Y/2`. The doubled support `2C` has at least `e - 2` labels and tails from
`2 (u + v) - 3Y < 1 - s`, so a prefix label in `b - 2C` would complete the target. All the
prefix mass lies in at most two labels, each of width at most `s - a`, and so
`P(s) ≤ 2 (s - a)/e ≤ 2 (s - a)/9 ≤ B`.

At `s = 79/280` and `B = 1/20` the bound excludes every actual period of scale `t` in
`[g, 1/5]`, where `g = 4 (s - a - B)/3`, for scales `a < 29/224` (`period_lt`). -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row1

open Shared

/-- **The two-window bound.** On multiples of 420 with `P(s) > B` and `2 (s - a) ≤ 9 B`, two
last windows of an actual period `Y` at cutoffs `u ≤ v` with `2 (u + v) ≤ 1 + Y` and
`s < 1 - 2 (u + v) + 3 Y` carry at most `Y/2`. -/
theorem windowMass_pair_le_half {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s B Y u v : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hB : B < P s) (has : a ≤ s) (hs1 : s < 1) (hgate : 2 * (s - a) ≤ 9 * B)
    (hy : IsActualPeriod U S y Y) (hu : 0 ≤ u) (huv : u ≤ v) (hbudget : 2 * (u + v) ≤ 1 + Y)
    (hheight : s < 1 - 2 * (u + v) + 3 * Y) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
  classical
  by_contra! hex
  have ha0 : 0 ≤ a := ge_of_tendsto' hP.scale fun n => by positivity
  have hs0 : 0 ≤ s := ha0.trans has
  have hEven : ∀ᶠ n : ℕ in U, Even n := h420.mono fun n h =>
    even_iff_two_dvd.mpr ((show 2 ∣ 420 by norm_num).trans h)
  obtain ⟨e, b, A, C, U', V', θ, -, he0, hodd, -, -, h0A, hAC, hmiss, -, hhalf, -, -, hθ, hev⟩ :=
    saturatedWindowPair_profile hP hEven hy hu huv hbudget
      (δ := windowMass P Y u + windowMass P Y v - Y / 2) (by ring) (by linarith)
  have : NeZero e := ⟨he0.ne'⟩
  have hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b := hev.mono fun _ h => h.1
  -- The half-word labels have tails from `h₀`, and their pairwise sums from `2 h₀`.
  set h₀ := max 0 (u + v - 3 * Y / 2) with hh₀
  have hlow : h₀ + h₀ < 1 - s := by
    have : h₀ < (1 - s) / 2 := max_lt (by linarith) (by linarith)
    linarith
  have htail (c : ZMod e) (hc : c ∈ A + C) : LabelTail U S e c h₀ := by
    have h := labelTail_of_error (C := u + v - 3 * Y / 2) (c := c) hP.le_atTop hθ
      (hev.mono fun n hn z hz hzc => hn.2.2 z (by rw [hz]; exact hc) hzc.le)
    intro ε hε
    filter_upwards [h ε hε] with n hn z hz hzc
    refine hn z hz ((mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)).trans hzc)
    linarith [le_max_right 0 (u + v - 3 * Y / 2)]
  have htail₂ (c : ZMod e) (hc : c ∈ (A + C) + (A + C)) : LabelTail U S e c (h₀ + h₀) := by
    obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Finset.mem_add.mp hc
    exact T2.labelTail_add_labelTail hP.le_atTop (le_max_left _ _) (le_max_left _ _)
      (htail c₁ hc₁) (htail c₂ hc₂)
  -- A positive-mass label of the prefix avoids the reflection of the doubled support.
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U hs0 e
  have hfree (r : ZMod e) (hr : 0 < μ r) : b - r ∉ (A + C) + (A + C) := by
    intro hmem
    have hrow := labelLeastRow (k := 1) (C := h₀ + h₀) hP hL hb hr
      (add_nonneg (le_max_left _ _) (le_max_left _ _)) (by simpa using htail₂ _ hmem)
    have hpack := (labelPacking he0 hP hs0 hL hr).1
    simp only [Nat.cast_one, one_mul] at hrow
    linarith
  -- At most two labels carry mass.
  have hC0 : (0 : ZMod e) ∈ A + C := by simpa using Finset.add_mem_add h0A (hAC h0A)
  have hdouble := T2.halfSupport_double_card hC0 hhalf hmiss
  set Pos := Finset.univ.filter fun r : ZMod e => 0 < μ r with hPosdef
  set Ref := ((A + C) + (A + C)).image fun c => b - c with hRefdef
  have hdisj : Disjoint Pos Ref := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr'
    exact hfree _ (Finset.mem_filter.mp hr).2 (by simpa using hc)
  have hRef : Ref.card = ((A + C) + (A + C)).card :=
    Finset.card_image_of_injective _ sub_right_injective
  have hcard : Pos.card + Ref.card ≤ e := by
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa using Finset.card_le_univ (Pos ∪ Ref)
  have hPos : Pos.card ≤ 2 := by omega
  -- The prefix mass lies in those labels.
  have hwidth (r : ZMod e) : μ r ≤ s - a :=
    (labelMass_le_width he0 hP hs0 hL r).trans (max_le (by linarith) le_rfl)
  have hmass : (e : ℝ) * P s ≤ 2 * (s - a) := by
    rw [← sum_labelMass hP.toIsProfile hL,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r => 0 < μ r)]
    have h₁ : ∑ r ∈ Pos, μ r ≤ Pos.card * (s - a) := by
      simpa using Finset.sum_le_card_nsmul Pos μ (s - a) fun r _ => hwidth r
    have h₂ : ∑ r ∈ Finset.univ.filter (fun r => ¬ 0 < μ r), μ r ≤ 0 :=
      Finset.sum_nonpos fun r hr => not_lt.mp (Finset.mem_filter.mp hr).2
    have h₃ : (Pos.card : ℝ) ≤ 2 := by exact_mod_cast hPos
    have h₄ := mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr has)
    linarith
  -- The order is odd and does not divide 420, so it is at least nine.
  have hnd : ¬ e ∣ 420 := by
    obtain ⟨n, hn, hsat⟩ := (h420.and hev).exists
    exact fun h => hsat.2.1.targetNotDvd (h.trans hn)
  have he9 : 9 ≤ e := by
    obtain ⟨k, hk⟩ := hodd
    by_contra! h
    have hk3 : k ≤ 3 := by omega
    rw [hk] at hnd
    interval_cases k <;> exact hnd (by decide)
  have hPs := profile_nonneg hP.toIsProfile s
  have he9' : (9 : ℝ) ≤ e := by exact_mod_cast he9
  nlinarith [mul_le_mul_of_nonneg_right he9' hPs]

/-- The least positive member is a member. -/
theorem leastPositive_mem (T : AddSubmonoid ℕ) : leastPositive T ∈ T := by
  classical
  by_cases h : {x : ℕ | 0 < x ∧ x ∈ T}.Nonempty
  · exact (Nat.sInf_mem h).2
  · rw [Set.not_nonempty_iff_eq_empty] at h
    simp [leastPositive, h]

/-- A profile is at most the width above the scale. -/
theorem profile_le_width {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile l S P a) (z : ℝ) : P z ≤ max 0 (z - a) := by
  have h0 := profileZeroBelowScale l S P a hP.toIsProfile hP.scale
  rcases le_total z a with h | h
  · rw [h0 z h]
    exact le_max_left _ _
  · have hsub := profile_sub_le hP.toIsProfile h
    rw [h0 a le_rfl] at hsub
    exact le_max_of_le_right (by linarith)

/-- Twice a member sequence of scale `t > 0` is an actual period of scale `2t`. -/
theorem isActualPeriod_two_mul {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {z : ℕ → ℕ} {t : ℝ}
    (hz : ∀ᶠ n in l, z n ∈ S n) (ht : Tendsto (fun n => (z n : ℝ) / n) l (𝓝 t)) (h0 : 0 < t) :
    IsActualPeriod l S (fun n => 2 * z n) (2 * t) :=
  ⟨hz.mono fun n h => by simpa only [two_mul] using (S n).add_mem h h,
    by simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using ht.const_mul 2,
    by linarith⟩

/-- The sum of two member sequences of scales `t₁, t₂` with `t₁ + t₂ > 0` is an actual period
of scale `t₁ + t₂`. -/
theorem isActualPeriod_add {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {z w : ℕ → ℕ} {t₁ t₂ : ℝ}
    (hz : ∀ᶠ n in l, z n ∈ S n) (hw : ∀ᶠ n in l, w n ∈ S n)
    (hzt : Tendsto (fun n => (z n : ℝ) / n) l (𝓝 t₁))
    (hwt : Tendsto (fun n => (w n : ℝ) / n) l (𝓝 t₂)) (h0 : 0 < t₁ + t₂) :
    IsActualPeriod l S (fun n => z n + w n) (t₁ + t₂) :=
  ⟨(hz.and hw).mono fun n h => (S n).add_mem h.1 h.2,
    by simpa only [Nat.cast_add, add_div] using hzt.add hwt, h0⟩

/-- **Excluded periods.** On multiples of 420 with `P(79/280) > 1/20` at a scale
`a < 29/224`, an actual period of scale `t ≤ 1/5` has `t < g = 4 (s - a - B)/3`. At `t ≥ g`
the two-window bound at two slots `s` gives `Z_t(s) ≤ t/4`, and packing below the window gives
`P(s) ≤ max (t/4) (s - a - 3t/4) ≤ B`. A period with `g ≤ t ≤ 1/5` forces `a ≥ 23/280`, which
gives the gate `2 (s - a) ≤ 9 B`. -/
theorem period_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}
    {y : ℕ → ℕ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hex : 1 / 20 < P (79 / 280)) (ha : a < 29 / 224)
    (hy : IsActualPeriod U S y t) (ht : t ≤ 1 / 5) : t < 4 * (79 / 280 - a - 1 / 20) / 3 := by
  by_contra! hgt
  have hw := windowMass_pair_le_half (u := 79 / 280) (v := 79 / 280) hP h420 hex
    (by linarith) (by norm_num) (by linarith) hy (by norm_num) le_rfl (by linarith)
    (by linarith)
  have hp := profile_le_width hP (79 / 280 - t)
  unfold windowMass at hw
  rcases le_total (79 / 280 - t - a) 0 with h | h
  · rw [max_eq_left h] at hp
    linarith
  · rw [max_eq_right h] at hp
    linarith

end Erdos361.Row1
