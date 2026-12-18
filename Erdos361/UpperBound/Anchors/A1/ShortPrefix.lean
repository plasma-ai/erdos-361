module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.A1.Doubled
import Erdos361.UpperBound.Anchors.A1.ThreeLev
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Anchor A1 with the short prefix

On `327/5000 ≤ a ≤ 4/55` the doubled pair at the cutoffs `c` and `u = (1 + a)/2 - c`, the
sixfold bound at `c - 2a` and the doubled strip `(u, c - a]` leave `P(c) ≤ μ - a/12 + p` for the
mass `p = P(b_*)` of the short prefix through `b_* = 1/2 - c - 3a/2`. Excess forces `p > a/12`,
and the limiting Lev block of the short prefix has step `d` and parameter `j` with `d j ≤ 5`. As
in `Bridge`, every bracket `U_h ≤ 1 ≤ L_{h+d}` is a polytope in `(a, p, b)` closed by
`linarith`, except step `5`, parameter `1` at `h = 10`. There a member `x_n` divisible by `5`
gives a hit at arity `11`, and the remaining case is the five-label count, the hypothesis
`FiveStep`. The sixfold bound is the hypothesis `Sixfold`. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.A1

open Shared

open Classical in
/-- **The doubled strip.** Twofold sums of members of `S_n` in `(u n, t n]` contain no
complementary pair about `n - x_n`, since one more `x_n` would reach `n`. With
`2(t + u) ≤ 1 - a`, growth `|2A| ≥ 2|A| - 1` bounds the strip by a quarter of the symmetric
interval `[2u, 1 - a - 2u]`. -/
theorem strip {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t u : ℝ}
    (hP : StandingProfile U S P a) (hu : 0 ≤ u) (htu : 2 * (t + u) ≤ 1 - a) :
    4 * (P t - P u) ≤ max 0 (1 - a - 4 * u) := by
  have hl := hP.le_atTop
  rcases le_or_gt t u with htu' | htu'
  · have := profile_monotone hP.toIsProfile htu'
    linarith [le_max_left 0 (1 - a - 4 * u)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- A cutoff `t' ≤ t` within `ε/4` of `t` with `2(t' + u) < 1 - a`.
  set t' : ℝ := max u (t - ε / 4) with ht'
  have ht'u : u ≤ t' := le_max_left _ _
  have ht't : t' ≤ t := max_le htu'.le (by linarith)
  have hlt : 2 * (t' + u) < 1 - a := by
    rcases le_total u (t - ε / 4) with h | h
    · rw [ht', max_eq_right h]
      linarith
    · rw [ht', max_eq_left h]
      linarith
  let T (n : ℕ) := ⌊t' * n⌋₊
  let V (n : ℕ) := ⌊u * n⌋₊
  let x (n : ℕ) := leastPositive (S n)
  have hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 u) :=
    tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le hu))
  -- Eventually `2 T + 2 V + 2 + x_n ≤ n`.
  have hlim : Tendsto (fun n => ((2 * t' + 2 * u) * n + 2 + (x n : ℝ)) / n) U
      (𝓝 (2 * t' + 2 * u + a)) :=
    tendsto_add_div (tendsto_div_of_abs_sub_le hl (K := 2)
      (Eventually.of_forall fun n => by rw [add_sub_cancel_left]; norm_num)) hP.scale
  have hbig : ∀ᶠ n in U, 2 * T n + 2 * V n + 2 + x n ≤ n := by
    filter_upwards [hlim.eventually (gt_mem_nhds (by linarith : 2 * t' + 2 * u + a < 1)),
      hl (eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [div_lt_iff₀ hn', one_mul] at hn
    have hT : (T n : ℝ) ≤ t' * n := Nat.floor_le (mul_nonneg (hu.trans ht'u) hn'.le)
    have hVn : (V n : ℝ) ≤ u * n := Nat.floor_le (mul_nonneg hu hn'.le)
    exact_mod_cast (show (2 * T n + 2 * V n + 2 + x n : ℝ) ≤ n by linarith)
  -- The finite bound `4 |A| ≤ n - x_n - 4 V - 1` for the members `A` of `(V, T]`.
  have hfin : ∀ᶠ n in U, 4 * ((semigroupPrefixCard (S n) (T n) : ℝ) -
      semigroupPrefixCard (S n) (V n)) ≤ max 0 ((n : ℝ) - x n - 4 * V n - 1) := by
    filter_upwards [hP.omits, hbig] with n hn hbig
    have hxS : x n ∈ S n := by
      by_cases h : ({z | 0 < z ∧ z ∈ S n} : Set ℕ).Nonempty
      · exact (Nat.sInf_mem h).2
      · simp [x, leastPositive, Set.not_nonempty_iff_eq_empty.mp h]
    have hm : n - x n ∉ S n := fun h => hn (by
      have := (S n).add_mem h hxS
      rwa [Nat.sub_add_cancel (by omega : x n ≤ n)] at this)
    have hA : (semigroupPrefixCard (S n) (T n) : ℝ) - semigroupPrefixCard (S n) (V n) ≤
        ((Finset.Ioc (V n) (T n)).filter (· ∈ S n)).card := by
      rcases le_total (V n) (T n) with h | h
      · rw [semigroupPrefixCard_eq_add (S n) h]
        push_cast
        linarith
      · have h' : (semigroupPrefixCard (S n) (T n) : ℝ) ≤ semigroupPrefixCard (S n) (V n) := by
          exact_mod_cast semigroupPrefixCard_mono (S n) h
        linarith [Nat.cast_nonneg (α := ℝ) ((Finset.Ioc (V n) (T n)).filter (· ∈ S n)).card]
    set A := (Finset.Ioc (V n) (T n)).filter (· ∈ S n) with hAdef
    rcases A.eq_empty_or_nonempty with hA0 | hAne
    · rw [hA0, Finset.card_empty, Nat.cast_zero] at hA
      linarith [le_max_left 0 ((n : ℝ) - x n - 4 * V n - 1)]
    have hAB : ∀ w ∈ A + A, 2 * V n + 2 ≤ w ∧ w ≤ 2 * T n ∧ w ∈ S n := by
      intro w hw
      obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hw
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
      rw [Finset.mem_Ioc] at hp1 hq1
      exact ⟨by omega, by omega, (S n).add_mem hp2 hq2⟩
    -- The sums `A + A` and their reflections about `n - x_n` lie in `J`.
    set J := Finset.Icc (2 * V n + 2) (n - x n - 2 * V n - 2) with hJdef
    have hB : A + A ⊆ J.filter (· ∈ S n) := fun w hw => by
      obtain ⟨h1, h2, h3⟩ := hAB w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, by omega⟩, h3⟩
    have hB' : (A + A).image (fun w => n - x n - w) ⊆ J.filter (fun z => n - x n - z ∈ S n) := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨h1, h2, h3⟩ := hAB w hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rwa [show n - x n - (n - x n - w) = w by omega]
    have hinj : ((A + A).image (fun w => n - x n - w)).card = (A + A).card :=
      Finset.card_image_of_injOn fun w hw w' hw' h => by
        have h1 := hAB w hw
        have h2 := hAB w' hw'
        omega
    have hpair := pairCount (S n) (n - x n) J hm fun z hz => by
      rw [hJdef, Finset.mem_Icc] at hz
      omega
    have hgrow := sumsetGrowth 2 (fun _ => A) (by norm_num) fun _ => hAne
    simp only [sumFinset_two, Fin.sum_univ_two] at hgrow
    have h1 := Finset.card_le_card hB
    have h2 := Finset.card_le_card hB'
    have hJ : J.card = n - x n - 2 * V n - 2 + 1 - (2 * V n + 2) := Nat.card_Icc _ _
    have hAc : 1 ≤ A.card := hAne.card_pos
    have hnat : 4 * A.card + 4 * V n + x n + 1 ≤ n := by omega
    have hreal : (4 * A.card + 4 * V n + x n + 1 : ℝ) ≤ n := by exact_mod_cast hnat
    linarith [le_max_right 0 ((n : ℝ) - x n - 4 * V n - 1)]
  have hTl : Tendsto (fun n => (semigroupPrefixCard (S n) (T n) : ℝ) / n) U (𝓝 (P t')) :=
    hP.tendsto t'
  have hVl : Tendsto (fun n => (semigroupPrefixCard (S n) (V n) : ℝ) / n) U (𝓝 (P u)) :=
    hP.tendsto u
  have hL := tendsto_mul_div 4 (tendsto_sub_div hTl hVl)
  have hone : Tendsto (fun n : ℕ => ((n : ℝ) - 1) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le hl (K := 1)
      (Eventually.of_forall fun n => by rw [abs_le]; constructor <;> linarith)
  have hg : Tendsto (fun n : ℕ => ((n : ℝ) - x n - 4 * V n - 1) / n) U (𝓝 (1 - a - 4 * u)) :=
    (tendsto_sub_div (tendsto_sub_div hone hP.scale) (tendsto_mul_div 4 hV)).congr fun n => by
      simp only [x]
      ring
  have hR := tendsto_max_div (f := fun _ => (0 : ℝ)) (x := 0) (by simp) hg
  have hmain := le_of_eventually_le_div hL hR hfin
  have hlip := profile_sub_le hP.toIsProfile ht't
  have hε' : t - ε / 4 ≤ t' := by
    rw [ht']
    exact le_max_right _ _
  linarith

/-- **The sixfold bound.** On `327/5000 ≤ a ≤ 4/55`, excess at `c = 67/220` puts at most `a/6`
of projected mass modulo `x_n` through `c - 2a`. -/
def Sixfold : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → 327 / 5000 ≤ a → a ≤ 4 / 55 →
    3 / 55 < P (67 / 220) → windowMass P a (67 / 220 - 2 * a) ≤ a / 6

/-- **The five-label count.** Let the positive prefix of `S_n` through `b_* n`,
`b_* = 1/2 - c - 3a/2`, lie in the residue `ρ ≠ 0` modulo `5` and below `y_n ~ b n`, with
`5p ≤ b - a ≤ 10p` for `p = P(b_*) > a/12`, in the Lev bracket of step `5`, parameter `1` at
`h = 10`. Let the `h`-fold sums for `h ≥ 2` fill the residue `h ρ` between endpoints of scales
`h a + 2(b - a) - 10p` and `h a + (h - 2)(b - a) + 10p`. Then `P(c) ≤ μ`. -/
def FiveStep : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a b : ℝ) (y Γ : ℕ → ℕ)
    (ρ : ZMod 5),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → 327 / 5000 ≤ a → a ≤ 4 / 55 →
    a / 12 < P (1 / 2 - 67 / 220 - 3 * a / 2) →
    5 * P (1 / 2 - 67 / 220 - 3 * a / 2) ≤ b - a →
    b - a ≤ 10 * P (1 / 2 - 67 / 220 - 3 * a / 2) → b ≤ 1 / 2 - 67 / 220 - 3 * a / 2 →
    10 * a + 2 * (b - a) - 10 * P (1 / 2 - 67 / 220 - 3 * a / 2) < 1 →
    10 * a + 8 * (b - a) + 10 * P (1 / 2 - 67 / 220 - 3 * a / 2) ≤ 1 →
    1 ≤ 15 * a + 2 * (b - a) - 10 * P (1 / 2 - 67 / 220 - 3 * a / 2) → ρ ≠ 0 →
    Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b) →
    (∀ᶠ n in U, (leastPositive (S n) : ZMod 5) = ρ ∧ y n ∈ S n ∧ (y n : ZMod 5) = ρ ∧
      ∀ z ∈ S n, 1 ≤ z → z ≤ ⌊(1 / 2 - 67 / 220 - 3 * a / 2) * n⌋₊ →
        (z : ZMod 5) = ρ ∧ z ≤ y n) →
    (∀ h : ℕ, 2 ≤ h → ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod 5) = h * ρ →
      h * leastPositive (S n) + 5 * Γ n ≤ z → z + 5 * Γ n ≤ h * y n → z ∈ S n) →
    (∀ h : ℕ,
      Tendsto (fun n => ((h * leastPositive (S n) + 5 * Γ n : ℕ) : ℝ) / n) U
        (𝓝 (h * a + 2 * (b - a) - 10 * P (1 / 2 - 67 / 220 - 3 * a / 2))) ∧
      Tendsto (fun n => ((h * y n : ℕ) : ℝ) / n - ((5 * Γ n : ℕ) : ℝ) / n) U
        (𝓝 (h * a + (h - 2) * (b - a) + 10 * P (1 / 2 - 67 / 220 - 3 * a / 2)))) →
    P (67 / 220) ≤ 3 / 55

/-- **The short-prefix bound.** On `327/5000 ≤ a ≤ 4/55`, the doubled pair, the doubled strip
and the sixfold bound give `P(c) ≤ μ - a/12 + P(b_*)`. -/
theorem shortPrefix_bound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 327 / 5000 ≤ a)
    (ha' : a ≤ 4 / 55) (hH : 3 / 55 < P (67 / 220))
    (hsix : windowMass P a (67 / 220 - 2 * a) ≤ a / 6) :
    P (67 / 220) ≤ 3 / 55 - a / 12 + P (1 / 2 - 67 / 220 - 3 * a / 2) := by
  have ha0 : 0 < a := by linarith
  have hdp := doubledPair U S P a hP h420 ha hH (67 / 220) ((1 + a) / 2 - 67 / 220)
    (by norm_num) (by linarith) (by linarith)
  have hstrip := strip hP (t := 67 / 220 - a) (u := (1 + a) / 2 - 67 / 220) (by linarith)
    (by linarith)
  rw [max_eq_right (by linarith)] at hstrip
  have hmono := (windowMassBounds (U : Filter ℕ) S P _ a hP.toIsProfile
    (leastPositive_actualPeriod hP ha0)).1
    (show (1 + a) / 2 - 67 / 220 - a ≤ 67 / 220 - 2 * a by linarith)
  unfold windowMass at hdp hmono hsix
  rw [show (1 + a) / 2 - 67 / 220 - a - a = 1 / 2 - 67 / 220 - 3 * a / 2 by ring] at hmono
  linarith

set_option maxHeartbeats 1600000 in
/-- **The short-prefix brackets.** On `327/5000 ≤ a ≤ 4/55`, a short prefix of mass `p > a/12`
through `b_*` leaves no excess at `c = 67/220`, given the five-label count. -/
theorem short_lev (hfive : FiveStep) {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 327 / 5000 ≤ a)
    (ha' : a ≤ 4 / 55) (hH : 3 / 55 < P (67 / 220))
    (hp : a / 12 < P (1 / 2 - 67 / 220 - 3 * a / 2)) : False := by
  classical
  have ha0 : 0 < a := by linarith
  set s : ℝ := 1 / 2 - 67 / 220 - 3 * a / 2 with hs
  -- The prefix `X_n` through `s n`, its least member `x_n` and its greatest member `y_n`.
  let E (n : ℕ) := ⌊s * n⌋₊
  let X (n : ℕ) := (Finset.Icc 1 (E n)).filter (· ∈ S n)
  let x (n : ℕ) := leastPositive (S n)
  let y (n : ℕ) := if hn : (X n).Nonempty then (X n).max' hn else 0
  have hXcard : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P s)) := hP.tendsto s
  have hXpos : 0 < P s := by linarith
  have hXne : ∀ᶠ n in U, (X n).Nonempty := by
    filter_upwards [hXcard.eventually (lt_mem_nhds hXpos)] with n hn
    by_contra h
    have he : (X n).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
    simp [he] at hn
  have hXmin (n : ℕ) (hXn : (X n).Nonempty) :
      x n ∈ X n ∧ y n ∈ X n ∧ X n ⊆ Finset.Icc (x n) (y n) := by
    have hminS : x n ∈ {z | 0 < z ∧ z ∈ S n} := by
      apply Nat.sInf_mem
      obtain ⟨z, hz⟩ := hXn
      obtain ⟨hzB, hzS⟩ := Finset.mem_filter.mp hz
      exact ⟨z, (Finset.mem_Icc.mp hzB).1, hzS⟩
    have hlo (z : ℕ) (hz : z ∈ X n) : x n ≤ z :=
      Nat.sInf_le (show z ∈ {w | 0 < w ∧ w ∈ S n} from
        ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1, (Finset.mem_filter.mp hz).2⟩)
    have hyX : y n ∈ X n := by simpa only [y, dite_eq_left hXn] using (X n).max'_mem hXn
    have hyE := (Finset.mem_Icc.mp (Finset.mem_filter.mp hyX).1).2
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hminS.1, (hlo _ hyX).trans hyE⟩, hminS.2⟩,
      hyX, fun z hz => Finset.mem_Icc.mpr ⟨hlo _ hz, ?_⟩⟩
    simpa only [y, dite_eq_left hXn] using (X n).le_max' z hz
  have hEn (n : ℕ) : (E n : ℝ) ≤ s * n :=
    Nat.floor_le (mul_nonneg (by rw [hs]; linarith) (Nat.cast_nonneg n))
  obtain ⟨b, -, hbs, hbLim⟩ := Shared.boundedTendsto U (fun n => (y n : ℝ) / n) 0 s (by
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0), hXne] with n hn hXn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hyE := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hXmin n hXn).2.1).1).2
    exact ⟨by positivity, (div_le_iff₀ hn').mpr ((Nat.cast_le.mpr hyE).trans (hEn n))⟩)
  have hwLim : Tendsto (fun n => (((y n - x n : ℕ) : ℝ) / n)) U (𝓝 (b - a)) := by
    refine (hbLim.sub hP.scale).congr' ?_
    filter_upwards [hXne] with n hn
    have hX := hXmin n hn
    have hxy := (Finset.mem_Icc.mp (hX.2.2 hX.2.1)).1
    rw [Nat.cast_sub hxy, sub_div]
  obtain ⟨d, j, ρ, hd, hj, -, -, hstepEv, hwLo, hwHi, hblock, hends⟩ :=
    Shared.levLimitingBlock U X x y (P s) a (b - a) hP.le_atTop
      (hXne.mono fun n hn => hXmin n hn) hXcard hXpos hP.scale hwLim
  have hbs' : b ≤ 1 / 2 - 67 / 220 - 3 * a / 2 := hbs
  -- `d j ≤ 5`, since `d j p ≤ b - a ≤ b_* - a < 6p`.
  have hjd : d * j ≤ 5 := by
    by_contra! h
    have h' : (6 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' hXpos.le]
  have hd5 : d ≤ 5 := (Nat.le_mul_of_pos_right d hj).trans hjd
  have hj5 : j ≤ 5 := (Nat.le_mul_of_pos_left j hd).trans hjd
  have hd420 : d ∣ 420 := by interval_cases d <;> norm_num
  -- A straddle at an arity `k` on the lattice of `n` puts `n` in `S_n`.
  have hhit (k : ℕ) (hk : 2 * j ≤ k) (hkρ : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ)
      (hlo : (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P s < 1) :
      (k : ℝ) * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * P s ≤ 1 := by
    by_contra! hhi
    let Γ (n : ℕ) := d * levEndpoint ((y n - x n) / d) (X n).card
    have hLo := (hends k).1.eventually (gt_mem_nhds hlo)
    have hHi := (hends k).2.eventually (lt_mem_nhds hhi)
    have hnpos : ∀ᶠ n in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
    have hEv := ((((hnpos.and hP.omits).and hkρ).and (hblock k hk)).and hLo).and hHi
    obtain ⟨n, ⟨⟨⟨⟨⟨hn, hnS⟩, hnr⟩, hnb⟩, hnlower⟩, hnupper⟩⟩ := hEv.exists
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hL : ((k * x n + Γ n : ℕ) : ℝ) / n < 1 := hnlower
    have hU : 1 < ((k * y n : ℕ) : ℝ) / n - (Γ n : ℝ) / n := hnupper
    rw [div_lt_iff₀ hn', one_mul] at hL
    rw [← sub_div, lt_div_iff₀ hn', one_mul] at hU
    have hL' : k * x n + Γ n ≤ n := by exact_mod_cast hL.le
    have hU' : n + Γ n ≤ k * y n := by
      exact_mod_cast (show (n : ℝ) + Γ n ≤ ((k * y n : ℕ) : ℝ) by linarith)
    exact hnS (mem_of_mem_nsmul (fun w hw => (Finset.mem_filter.mp hw).2) (hnb n hnr hL' hU'))
  have hρ (k : ℕ) (hk : d ∣ k) : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ := by
    filter_upwards [h420] with n hn
    rw [(ZMod.natCast_eq_zero_iff n d).mpr (hd420.trans hn),
      (ZMod.natCast_eq_zero_iff k d).mpr hk, zero_mul]
  -- The brackets. `L` increases by `d a` per step, starts below `1` and ends above it.
  have hab : a + d * j * P s ≤ b := by linarith
  have hcross (h₀ N : ℕ) (hh₀ : 2 * j ≤ h₀) (hdh₀ : d ∣ h₀)
      (hL₀ : (h₀ : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P s < 1)
      (hLN : 1 ≤ ((h₀ + d * N : ℕ) : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P s) :
      ∃ i < N, ((h₀ + d * i : ℕ) : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P s < 1 ∧
        ((h₀ + d * i : ℕ) : ℝ) * a + ((h₀ + d * i : ℕ) - 2 * j) * (b - a) +
          j * (j + 1) * d * P s ≤ 1 ∧
        1 ≤ ((h₀ + d * (i + 1) : ℕ) : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P s := by
    obtain ⟨i, hi, hlt, hge⟩ := exists_cross
      (fun i => ((h₀ + d * i : ℕ) : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P s) N
      (by simpa using hL₀) hLN
    exact ⟨i, hi, hlt, hhit _ (by omega) (hρ _ (dvd_add hdh₀ (dvd_mul_right d i))) hlt, hge⟩
  interval_cases d <;> interval_cases j <;> first | omega | norm_num at hwLo hwHi hab
  · -- `d = 1, j = 1`: `h = 2, …, 16`.
    obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 2 14 (by norm_num) (by norm_num)
      (by norm_num; linarith) (by norm_num; linarith)
    interval_cases i <;> norm_num at hlt hU hge <;> linarith
  · -- `d = 1, j = 2`: `h = 4, …, 16`.
    obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 4 12 (by norm_num) (by norm_num)
      (by norm_num; linarith) (by norm_num; linarith)
    interval_cases i <;> norm_num at hlt hU hge <;> linarith
  · -- `d = 1, j = 3`: `h = 6, …, 16`.
    obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 6 10 (by norm_num) (by norm_num)
      (by norm_num; linarith) (by norm_num; linarith)
    interval_cases i <;> norm_num at hlt hU hge <;> linarith
  · -- `d = 1, j = 4`: `h = 8, …, 16`.
    obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 8 8 (by norm_num) (by norm_num)
      (by norm_num; linarith) (by norm_num; linarith)
    interval_cases i <;> norm_num at hlt hU hge <;> linarith
  · -- `d = 1, j = 5`: `h = 10, …, 16`.
    obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 10 6 (by norm_num) (by norm_num)
      (by norm_num; linarith) (by norm_num; linarith)
    interval_cases i <;> norm_num at hlt hU hge <;> linarith
  · -- `d = 2, j = 1`: `h = 2, 4, …, 16`.
    obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 2 7 (by norm_num) (by norm_num)
      (by norm_num; linarith) (by norm_num; linarith)
    interval_cases i <;> norm_num at hlt hU hge <;> linarith
  · -- `d = 2, j = 2`: `h = 4, 6, …, 16`.
    obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 4 6 (by norm_num) (by norm_num)
      (by norm_num; linarith) (by norm_num; linarith)
    interval_cases i <;> norm_num at hlt hU hge <;> linarith
  · -- `d = 3, j = 1`: `h = 3, 6, …, 18`.
    obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 3 5 (by norm_num) (by norm_num)
      (by norm_num; linarith) (by norm_num; linarith)
    interval_cases i <;> norm_num at hlt hU hge <;> linarith
  · -- `d = 4, j = 1`: `h = 4, 8, 12, 16`.
    obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 4 3 (by norm_num) (by norm_num)
      (by norm_num; linarith) (by norm_num; linarith)
    interval_cases i <;> norm_num at hlt hU hge <;> linarith
  · -- `d = 5, j = 1`: `h = 5, 10, 15, 20`; the bracket at `h = 10` admits excess.
    obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 5 3 (by norm_num) (by norm_num)
      (by norm_num; linarith) (by norm_num; linarith)
    interval_cases i
    · norm_num at hlt hU hge
      linarith
    · norm_num at hlt hU hge
      by_cases hρ0 : ρ = 0
      · -- `5 ∣ x_n`: arity `11` lies on the lattice of `n`.
        subst hρ0
        have h11 := hhit 11 (by norm_num)
          ((hρ 0 (dvd_zero 5)).mono fun n hn => by rw [hn, mul_zero, mul_zero])
          (by norm_num; linarith)
        norm_num at h11
        linarith
      · -- The five-label count.
        have hlab : ∀ᶠ n in U, (leastPositive (S n) : ZMod 5) = ρ ∧ y n ∈ S n ∧
            (y n : ZMod 5) = ρ ∧ ∀ z ∈ S n, 1 ≤ z → z ≤ ⌊s * n⌋₊ →
              (z : ZMod 5) = ρ ∧ z ≤ y n := by
          filter_upwards [hXne, hstepEv] with n hXn hstepn
          obtain ⟨-, hyX, hXsub⟩ := hXmin n hXn
          have hres (z : ℕ) (hzX : z ∈ X n) : (z : ZMod 5) = ρ := by
            have hxz := (Finset.mem_Icc.mp (hXsub hzX)).1
            have h5 : 5 ∣ z - x n := by
              have := Finset.gcd_dvd (f := (· - x n)) hzX
              rwa [← differenceStep, hstepn.1] at this
            rw [← hstepn.2.2]
            exact (ZMod.natCast_eq_natCast_iff' z (x n) 5).mpr (by omega)
          refine ⟨hstepn.2.2, (Finset.mem_filter.mp hyX).2, hres _ hyX, fun z hz h1 hzE => ?_⟩
          have hzX : z ∈ X n := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hzE⟩, hz⟩
          exact ⟨hres z hzX, (Finset.mem_Icc.mp (hXsub hzX)).2⟩
        have hP5 := hfive U S P a b y (fun n => levEndpoint ((y n - x n) / 5) (X n).card) ρ hP
          h420 ha ha' hp (by rw [← hs]; linarith) (by rw [← hs]; linarith) hbs'
          (by rw [← hs]; linarith) (by rw [← hs]; linarith) (by rw [← hs]; linarith) hρ0 hbLim hlab
          (fun h hh => (hblock h (by omega)).mono fun n hn z hz hlo hhi =>
            mem_of_mem_nsmul (fun w hw => (Finset.mem_filter.mp hw).2) (hn z hz hlo hhi))
          (fun h => by
            have := hends h
            rw [← hs]
            norm_num at this ⊢
            exact this)
        linarith
    · norm_num at hlt hU hge
      linarith

/-- **Anchor A1 at `327/5000 ≤ a ≤ 4/55`** (A1.5), given the sixfold bound and the five-label
count. -/
theorem five (hsix : Sixfold) (hfive : FiveStep) :
    ScaledPrefixBound 420 (67 / 220) (3 / 55) (327 / 5000) (4 / 55) :=
  scaledPrefixBound_of_profiles fun U S P a hP hS _ haLo haHi hlt => by
    have h420 : ∀ᶠ n in U, 420 ∣ n := hS.mono fun _ h => h.1
    have hbound := shortPrefix_bound hP h420 haLo haHi hlt (hsix U S P a hP h420 haLo haHi hlt)
    exact short_lev hfive hP h420 haLo haHi hlt (by linarith)

end Erdos361.A1
