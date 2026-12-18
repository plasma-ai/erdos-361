module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.A1.ThreeLev
import Erdos361.UpperBound.Anchors.A1.TwoGrowth
import Erdos361.UpperBound.Anchors.A1.TwoMixed
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Anchor A1 with two windows: the translated Lev intervals

On `6/55 ≤ a ≤ 153/1100` the mixed claim leaves `3 P(c) ≤ a + 2p` for the mass `p = P(c - a)` of
the short prefix `X_n` through `(c - a) n`. Excess forces `a + 2p > 3μ`, and the limiting Lev
block of `X_n` has step `d` and parameter `j` with `d j ≤ 3`. As in the three-window range, a
bracket `U_h ≤ 1 ≤ L_{h+e}` holds at consecutive arities on the lattice of `n`, and each bracket
is a polytope in `(a, p, b)` on which `linarith` finds the Farkas certificate. Three brackets
admit excess: step `1`, parameter `1` or `2`, at `h = 6`, closed by fivefold growth; and step
`2`, parameter `1`, odd `x_n`, at `h = 6`, which is the hypothesis `TwoOddStep`. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.A1

open Shared

/-- **The odd step.** Let the positive prefix of `S_n` through `(c - a) n` be odd and below
`y_n ~ b n`, with `2p ≤ b - a ≤ 4p` for `p = P(c - a)`, and let the `h`-fold sums for `h ≥ 2`
fill the integers of the parity of `h` between endpoints of scales `h a + 2(b - a) - 4p` and
`h a + (h - 2)(b - a) + 4p`. Under the mixed claim, `P(c) ≤ μ`. -/
def TwoOddStep : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a b : ℝ) (y Γ : ℕ → ℕ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → 6 / 55 ≤ a → a ≤ 153 / 1100 →
    3 * (P (67 / 220) - P (67 / 220 - a)) + P (67 / 220 - a) ≤ a →
    2 * P (67 / 220 - a) ≤ b - a → b - a ≤ 4 * P (67 / 220 - a) → b ≤ 67 / 220 - a →
    Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b) →
    (∀ᶠ n in U, ∀ z ∈ S n, 1 ≤ z → z ≤ ⌊(67 / 220 - a) * n⌋₊ → z % 2 = 1 ∧ z ≤ y n) →
    (∀ h : ℕ, 2 ≤ h → ∀ᶠ n in U, ∀ z : ℕ, z % 2 = h % 2 →
      h * leastPositive (S n) + 2 * Γ n ≤ z → z + 2 * Γ n ≤ h * y n → z ∈ S n) →
    (∀ h : ℕ,
      Tendsto (fun n => ((h * leastPositive (S n) + 2 * Γ n : ℕ) : ℝ) / n) U
        (𝓝 (h * a + 2 * (b - a) - 4 * P (67 / 220 - a))) ∧
      Tendsto (fun n => ((h * y n : ℕ) : ℝ) / n - ((2 * Γ n : ℕ) : ℝ) / n) U
        (𝓝 (h * a + (h - 2) * (b - a) + 4 * P (67 / 220 - a)))) →
    P (67 / 220) ≤ 3 / 55

set_option maxHeartbeats 1600000 in
/-- **The translated Lev intervals.** On `6/55 ≤ a ≤ 153/1100`, given the odd step, there is no
excess at `c = 67/220`. -/
theorem two_lev (hodd : TwoOddStep) {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 6 / 55 ≤ a)
    (ha' : a ≤ 153 / 1100) (hH : 3 / 55 < P (67 / 220)) : False := by
  classical
  have ha0 : 0 < a := by linarith
  have hl := hP.le_atTop
  set s : ℝ := 67 / 220 - a with hs
  have hmix := two_mixed hP h420 ha ha' hH
  have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale (s - a)
    (by rw [hs]; linarith)
  unfold windowMass at hmix
  rw [show (67 : ℝ) / 220 - a = s from rfl, hzero, sub_zero] at hmix
  have hp : (9 / 55 - a) / 2 < P s := by linarith
  -- The short prefix `X_n` through `s n`, its least member `x_n` and its greatest member `y_n`.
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
  have hlo (n z : ℕ) (hz : z ∈ X n) : x n ≤ z :=
    Nat.sInf_le (show z ∈ {w | 0 < w ∧ w ∈ S n} from
      ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1, (Finset.mem_filter.mp hz).2⟩)
  have hXmin (n : ℕ) (hXn : (X n).Nonempty) :
      x n ∈ X n ∧ y n ∈ X n ∧ X n ⊆ Finset.Icc (x n) (y n) := by
    have hminS : x n ∈ {z | 0 < z ∧ z ∈ S n} := by
      apply Nat.sInf_mem
      obtain ⟨z, hz⟩ := hXn
      obtain ⟨hzB, hzS⟩ := Finset.mem_filter.mp hz
      exact ⟨z, (Finset.mem_Icc.mp hzB).1, hzS⟩
    have hyX : y n ∈ X n := by simpa only [y, dite_eq_left hXn] using (X n).max'_mem hXn
    have hyE := (Finset.mem_Icc.mp (Finset.mem_filter.mp hyX).1).2
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hminS.1, (hlo n _ hyX).trans hyE⟩, hminS.2⟩,
      hyX, fun z hz => Finset.mem_Icc.mpr ⟨hlo n _ hz, ?_⟩⟩
    simpa only [y, dite_eq_left hXn] using (X n).le_max' z hz
  have hEn (n : ℕ) : (E n : ℝ) ≤ s * n :=
    Nat.floor_le (mul_nonneg (by rw [hs]; linarith) (Nat.cast_nonneg n))
  obtain ⟨b, -, hbs, hbLim⟩ := Shared.boundedTendsto U (fun n => (y n : ℝ) / n) 0 s (by
    filter_upwards [hl (eventually_gt_atTop 0), hXne] with n hn hXn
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
  have hbs' : b ≤ 67 / 220 - a := hbs
  -- `d j ≤ 3`, since `d j p ≤ b - a ≤ c - 2a < 4p`.
  have hjd : d * j ≤ 3 := by
    by_contra! h
    have h' : (4 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' hXpos.le]
  have hd3 : d ≤ 3 := (Nat.le_mul_of_pos_right d hj).trans hjd
  have hj3 : j ≤ 3 := (Nat.le_mul_of_pos_left j hd).trans hjd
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
  -- The brackets. `L` increases by `e a` per step `e`, starts below `1` and ends above it.
  have hab : a + d * j * P s ≤ b := by linarith
  have hcross (e h₀ N : ℕ) (hh₀ : 2 * j ≤ h₀)
      (hkρ : ∀ i, ∀ᶠ n : ℕ in U, (n : ZMod d) = ((h₀ + e * i : ℕ) : ℕ) * ρ)
      (hL₀ : (h₀ : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P s < 1)
      (hLN : 1 ≤ ((h₀ + e * N : ℕ) : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P s) :
      ∃ i < N, ((h₀ + e * i : ℕ) : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P s < 1 ∧
        ((h₀ + e * i : ℕ) : ℝ) * a + ((h₀ + e * i : ℕ) - 2 * j) * (b - a) +
          j * (j + 1) * d * P s ≤ 1 ∧
        1 ≤ ((h₀ + e * (i + 1) : ℕ) : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P s := by
    obtain ⟨i, hi, hlt, hge⟩ := exists_cross
      (fun i => ((h₀ + e * i : ℕ) : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P s) N
      (by simpa using hL₀) hLN
    exact ⟨i, hi, hlt, hhit _ (by omega) (hkρ i) hlt, hge⟩
  -- Fivefold growth for step `1`, through the cutoff `u n` with `u = min(c, 1 + a - 5b) - η`.
  set u : ℝ := min (67 / 220) (1 + a - 5 * b) - 1 / 1000 with hu
  have hgrowth (hd1 : d = 1) : P (67 / 220) - P s - (67 / 220 - u) ≤
      a - (P s + min (b - a) (2 * P s) + min (b - a) (3 * P s) + min (b - a) (4 * P s) +
        min (b - a) (5 * P s) - max (5 * (b - a) - a) 0) := by
    have hu0 : 0 ≤ u := by
      rw [hu]
      rcases le_total (67 / 220 : ℝ) (1 + a - 5 * b) with h | h
      · rw [min_eq_left h]
        norm_num
      · rw [min_eq_right h]
        linarith
    let T (n : ℕ) := ⌊u * n⌋₊
    have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 u) :=
      tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le hu0))
    have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
      tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
    have hgap : Tendsto (fun n => ((T n : ℝ) + 5 * y n - n - x n) / n) U
        (𝓝 (u + 5 * b - 1 - a)) :=
      (((hT.add (hbLim.const_mul 5)).sub hone).sub hP.scale).congr fun n => by ring
    have hneg : u + 5 * b - 1 - a < 0 := by
      have := min_le_right (67 / 220 : ℝ) (1 + a - 5 * b)
      rw [hu]
      linarith
    have hthree : ∀ᶠ n : ℕ in U, 3 ≤ (X n).card := by
      filter_upwards [hXcard.eventually (lt_mem_nhds (half_lt_self hXpos)),
        hl (eventually_ge_atTop ⌈6 / P s⌉₊)] with n hn hN
      have hN' : 6 / P s ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hN)
      have hn' : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hN'
      rw [lt_div_iff₀ hn'] at hn
      rw [div_le_iff₀ hXpos] at hN'
      exact_mod_cast (show (3 : ℝ) ≤ (X n).card by linarith)
    have hG := fivefold_limit hP ha0 (X := X) (hi := y) (T := T) (by
      filter_upwards [hXne, hstepEv, hthree, hgap.eventually (gt_mem_nhds hneg),
        hl (eventually_gt_atTop 0)] with n hXn hstepn h3 hgapn hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      obtain ⟨hxX, hyX, hXsub⟩ := hXmin n hXn
      rw [div_lt_iff₀ hn', zero_mul] at hgapn
      refine ⟨fun z hz => (Finset.mem_filter.mp hz).2, hxX, hyX, hXsub, hd1 ▸ hstepn.1, h3, ?_⟩
      exact_mod_cast (show (T n : ℝ) + 5 * y n < n + x n by linarith)) hXcard hwLim hT
    have hy := leastPositive_actualPeriod hP ha0
    have hlip := (windowMassBounds (U : Filter ℕ) S P _ a hP.toIsProfile hy).2.1 u (67 / 220)
      (by rw [hu]; linarith [min_le_left (67 / 220 : ℝ) (1 + a - 5 * b)])
    unfold windowMass at hlip
    unfold fivefoldBound at hG
    unfold windowMass at hG
    rw [show (67 : ℝ) / 220 - a = s from rfl] at hlip
    linarith
  have hu1 : 67 / 220 - u = max 0 (67 / 220 - (1 + a - 5 * b)) + 1 / 1000 := by
    rw [hu]
    rcases le_total (67 / 220 : ℝ) (1 + a - 5 * b) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
      ring
    · rw [min_eq_right h, max_eq_right (by linarith)]
      ring
  interval_cases d <;> interval_cases j <;> first | omega | norm_num at hwLo hwHi hab
  · -- `d = 1, j = 1`: `h = 2, …, 10`.
    have hG := hgrowth rfl
    rw [hu1, min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith),
      min_eq_left (by linarith)] at hG
    obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 1 2 8 (by norm_num) (fun i => hρ _ (one_dvd _))
      (by norm_num; linarith) (by norm_num; linarith)
    rcases le_total (5 * (b - a) - a) 0 with h₁ | h₁ <;>
      [rw [max_eq_right h₁] at hG; rw [max_eq_left h₁] at hG] <;>
      rcases le_total (67 / 220 - (1 + a - 5 * b)) 0 with h₂ | h₂ <;>
      [rw [max_eq_left h₂] at hG; rw [max_eq_right h₂] at hG; rw [max_eq_left h₂] at hG;
        rw [max_eq_right h₂] at hG] <;>
      interval_cases i <;> norm_num at hlt hU hge <;> linarith
  · -- `d = 1, j = 2`: `h = 4, …, 10`.
    have hG := hgrowth rfl
    rw [hu1, min_eq_right (by linarith), min_eq_left (by linarith), min_eq_left (by linarith),
      min_eq_left (by linarith)] at hG
    obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 1 4 6 (by norm_num) (fun i => hρ _ (one_dvd _))
      (by norm_num; linarith) (by norm_num; linarith)
    rcases le_total (5 * (b - a) - a) 0 with h₁ | h₁ <;>
      [rw [max_eq_right h₁] at hG; rw [max_eq_left h₁] at hG] <;>
      rcases le_total (67 / 220 - (1 + a - 5 * b)) 0 with h₂ | h₂ <;>
      [rw [max_eq_left h₂] at hG; rw [max_eq_right h₂] at hG; rw [max_eq_left h₂] at hG;
        rw [max_eq_right h₂] at hG] <;>
      interval_cases i <;> norm_num at hlt hU hge <;> linarith
  · -- `d = 1, j = 3`: `h = 6, …, 10`.
    obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 1 6 4 (by norm_num) (fun i => hρ _ (one_dvd _))
      (by norm_num; linarith) (by norm_num; linarith)
    interval_cases i <;> norm_num at hlt hU hge <;> linarith
  · -- `d = 2, j = 1`: by the parity of `x_n`.
    have h2 : (ρ : ZMod 2) = 0 ∨ ρ = 1 := by
      fin_cases ρ
      exacts [Or.inl rfl, Or.inr rfl]
    rcases h2 with rfl | rfl
    · -- Even `x_n`: every arity `h = 2, …, 10`.
      obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 1 2 8 (by norm_num)
        (fun i => (hρ 0 (dvd_zero 2)).mono fun n hn => by rw [hn, mul_zero, mul_zero])
        (by norm_num; linarith) (by norm_num; linarith)
      interval_cases i <;> norm_num at hlt hU hge <;> linarith
    · -- Odd `x_n`: the odd step.
      have hodd' := hodd U S P a b y (fun n => levEndpoint ((y n - x n) / 2) (X n).card) hP h420
        ha ha' hmix (by linarith) (by linarith) hbs' hbLim (by
          filter_upwards [hXne, hstepEv] with n hXn hstepn z hz h1 hzE
          have hzX : z ∈ X n := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hzE⟩, hz⟩
          obtain ⟨hxX, -, hXsub⟩ := hXmin n hXn
          have hzy := (Finset.mem_Icc.mp (hXsub hzX)).2
          have hxz := (Finset.mem_Icc.mp (hXsub hzX)).1
          have h2 : 2 ∣ z - x n := by
            have := Finset.gcd_dvd (f := (· - x n)) hzX
            rwa [← differenceStep, hstepn.1] at this
          have hx1 : x n % 2 = 1 := by
            have := hstepn.2.2
            rw [← ZMod.natCast_mod, show (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) by simp,
              ZMod.natCast_eq_natCast_iff'] at this
            simpa using this
          exact ⟨by omega, hzy⟩)
        (fun h hh => (hblock h (by omega)).mono fun n hn z hz hlo hhi => by
          have hzX := hn z (by
            rw [mul_one, ZMod.natCast_eq_natCast_iff']
            exact hz) hlo hhi
          exact mem_of_mem_nsmul (fun w hw => (Finset.mem_filter.mp hw).2) hzX)
        (fun h => by
          have := hends h
          norm_num at this ⊢
          exact this)
      linarith
  · -- `d = 3, j = 1`: `h = 3, 6, 9, 12`.
    obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 3 3 3 (by norm_num)
      (fun i => hρ _ (dvd_add (dvd_refl 3) (dvd_mul_right 3 i)))
      (by norm_num; linarith) (by norm_num; linarith)
    interval_cases i <;> norm_num at hlt hU hge <;> linarith

/-- **Anchor A1 at `6/55 ≤ a ≤ 153/1100`**, given the odd step. -/
theorem two_of_oddStep (hodd : TwoOddStep) :
    ScaledPrefixBound 420 (67 / 220) (3 / 55) (6 / 55) (153 / 1100) :=
  scaledPrefixBound_of_profiles fun _ _ _ _ hP hS _ haLo haHi hlt =>
    two_lev hodd hP (hS.mono fun _ h => h.1) haLo haHi hlt

end Erdos361.A1
