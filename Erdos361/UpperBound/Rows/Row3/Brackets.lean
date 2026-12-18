module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.A1.ThreeLev
import Erdos361.UpperBound.Rows.Row3.DoubleGrowth
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Row 3: the divergent brackets below `c/5`

On `1099/20000 ≤ a ≤ c/5`, excess at `c = 67/220` on multiples of `60060` leaves the donor,
the prefix through `t₄ = c - 4a`, with mass `p > μ - 7a/8 - δ` (`DoubleGrowth.double_low`).
Its limiting Lev block has step `d` and parameter `k` with `d k p ≤ b - a ≤ d(k + 1) p`, so
`6p > c - 5a ≥ b - a` gives `d k ≤ 5`. As in `A1.bracket_low`, the translated Lev intervals
`[L_h, U_h]` of the multiples of `d` cross `1` at a last arity `H` with `U_H ≤ 1 ≤ L_{H+d}`.
Every bracket is a polytope in `(a, b, p)` without points, except `(d, k, H) = (1, 1, 16)`
above `91/1650`, which `late_bracket` returns for the central grid. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row3

open Shared A1

/-- The donor of range D: the members of `S` in `[1, (c - 4a) n]`. -/
noncomputable def lateDonor (S : AddSubmonoid ℕ) (a : ℝ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 ⌊(67 / 220 - 4 * a) * n⌋₊).filter (· ∈ S)

/-- The greatest member of the donor, and `0` when it is empty. -/
noncomputable def lateDonorTop (S : AddSubmonoid ℕ) (a : ℝ) (n : ℕ) : ℕ :=
  if h : (lateDonor S a n).Nonempty then (lateDonor S a n).max' h else 0

theorem mem_lateDonor {S : AddSubmonoid ℕ} {a : ℝ} {n z : ℕ} :
    z ∈ lateDonor S a n ↔ (1 ≤ z ∧ z ≤ ⌊(67 / 220 - 4 * a) * n⌋₊) ∧ z ∈ S := by
  classical
  unfold lateDonor
  rw [Finset.mem_filter, Finset.mem_Icc]

/-- The bracket `(d, k, H) = (1, 1, 16)` of the donor at `p = P(c - 4a)`: its top `y_n` has scale
`b`, its Lev intervals `[h x_n + Γ_n, h y_n - Γ_n]` lie in `S_n` with limiting ends
`L_h = h a + 2(b - a) - 2p` and `U_h = h a + (h - 2)(b - a) + 2p`, and `a + p ≤ b ≤ c - 4a`,
`b - a ≤ 2p`, `U₁₆ ≤ 1 ≤ L₁₇` and `p > μ - 7a/8`. -/
structure LateBracket (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a b : ℝ)
    (Γ : ℕ → ℕ) : Prop where
  top : Tendsto (fun n => (lateDonorTop (S n) a n : ℝ) / n) U (𝓝 b)
  mem : ∀ᶠ n in U, leastPositive (S n) ∈ S n ∧ lateDonorTop (S n) a n ∈ S n
  gap : ∀ᶠ n in U, ∀ z ∈ S n, 1 ≤ z → z ≤ ⌊(67 / 220 - 4 * a) * n⌋₊ →
    z ≤ lateDonorTop (S n) a n
  lev : ∀ h : ℕ, 2 ≤ h → ∀ᶠ n in U, ∀ z : ℕ, h * leastPositive (S n) + Γ n ≤ z →
    z + Γ n ≤ h * lateDonorTop (S n) a n → z ∈ S n
  ends : ∀ h : ℕ,
    Tendsto (fun n => ((h * leastPositive (S n) + Γ n : ℕ) : ℝ) / n) U
      (𝓝 (h * a + 2 * (b - a) - 2 * P (67 / 220 - 4 * a))) ∧
    Tendsto (fun n => ((h * lateDonorTop (S n) a n : ℕ) : ℝ) / n - (Γ n : ℝ) / n) U
      (𝓝 (h * a + (h - 2) * (b - a) + 2 * P (67 / 220 - 4 * a)))
  excess : 3 / 55 - 7 * a / 8 < P (67 / 220 - 4 * a)
  low : a + P (67 / 220 - 4 * a) ≤ b
  wide : b - a ≤ 2 * P (67 / 220 - 4 * a)
  high : b ≤ 67 / 220 - 4 * a
  u16 : 16 * a + 14 * (b - a) + 2 * P (67 / 220 - 4 * a) ≤ 1
  l17 : 1 ≤ 17 * a + 2 * (b - a) - 2 * P (67 / 220 - 4 * a)

set_option maxHeartbeats 1600000 in
/-- **The divergent brackets**. On `1099/20000 ≤ a ≤ c/5`, excess at
`c = 67/220` leaves only the bracket `(d, k, H) = (1, 1, 16)`, above `91/1650`: the donor has
step `1` and Lev parameter `1`, and `LateBracket` holds. -/
theorem late_bracket {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h60060 : ∀ᶠ n in U, 60060 ∣ n) (ha : 1099 / 20000 ≤ a)
    (ha' : a ≤ 67 / 1100) (hH : 3 / 55 < P (67 / 220)) :
    91 / 1650 ≤ a ∧ ∃ (b : ℝ) (Γ : ℕ → ℕ), LateBracket U S P a b Γ := by
  classical
  have ha0 : 0 < a := by linarith
  have hneed := double_low hP h60060 ha ha' hH
  -- The donor `X_n`, its least member `x_n` and its greatest member `y_n`.
  let X (n : ℕ) := lateDonor (S n) a n
  let x (n : ℕ) := leastPositive (S n)
  let y (n : ℕ) := lateDonorTop (S n) a n
  have hXcard : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P (67 / 220 - 4 * a))) :=
    hP.tendsto (67 / 220 - 4 * a)
  -- `6p > c - 5a` on both pieces.
  have hp6 : 67 / 220 - 5 * a < 6 * P (67 / 220 - 4 * a) := by
    rcases le_total a (91 / 1650) with h | h
    · rw [max_eq_right (by linarith)] at hneed
      linarith
    · rw [max_eq_left (by linarith)] at hneed
      linarith
  have hXpos : 0 < P (67 / 220 - 4 * a) := by linarith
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
      obtain ⟨⟨hz1, -⟩, hzS⟩ := mem_lateDonor.mp hz
      exact ⟨z, hz1, hzS⟩
    have hlo (z : ℕ) (hz : z ∈ X n) : x n ≤ z :=
      Nat.sInf_le (show z ∈ {w | 0 < w ∧ w ∈ S n} from
        ⟨(mem_lateDonor.mp hz).1.1, (mem_lateDonor.mp hz).2⟩)
    have hy : y n = (X n).max' hXn := dite_eq_left hXn
    have hyX : y n ∈ X n := hy ▸ (X n).max'_mem hXn
    have hyE := (mem_lateDonor.mp hyX).1.2
    refine ⟨mem_lateDonor.mpr ⟨⟨hminS.1, (hlo _ hyX).trans hyE⟩, hminS.2⟩, hyX,
      fun z hz => Finset.mem_Icc.mpr ⟨hlo _ hz, ?_⟩⟩
    exact hy ▸ (X n).le_max' z hz
  have hEn (n : ℕ) : (⌊(67 / 220 - 4 * a) * n⌋₊ : ℝ) ≤ (67 / 220 - 4 * a) * n :=
    Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n))
  obtain ⟨b, -, hbs, hbLim⟩ := Shared.boundedTendsto U (fun n => (y n : ℝ) / n) 0
    (67 / 220 - 4 * a) (by
      filter_upwards [hP.le_atTop (eventually_gt_atTop 0), hXne] with n hn hXn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hyE := (mem_lateDonor.mp (hXmin n hXn).2.1).1.2
      exact ⟨by positivity, (div_le_iff₀ hn').mpr ((Nat.cast_le.mpr hyE).trans (hEn n))⟩)
  have hwLim : Tendsto (fun n => (((y n - x n : ℕ) : ℝ) / n)) U (𝓝 (b - a)) := by
    refine (hbLim.sub hP.scale).congr' ?_
    filter_upwards [hXne] with n hn
    have hX := hXmin n hn
    have hxy := (Finset.mem_Icc.mp (hX.2.2 hX.2.1)).1
    rw [Nat.cast_sub hxy, sub_div]
  obtain ⟨d, j, ρ, hd, hj, -, -, -, hwLo, hwHi, hblock, hends⟩ :=
    Shared.levLimitingBlock U X x y (P (67 / 220 - 4 * a)) a (b - a) hP.le_atTop
      (hXne.mono fun n hn => hXmin n hn) hXcard hXpos hP.scale hwLim
  -- `d j ≤ 5`, since `d j p ≤ b - a ≤ c - 5a < 6p`.
  have hjd : d * j ≤ 5 := by
    by_contra! h
    have h' : (6 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' hXpos.le]
  have hd5 : d ≤ 5 := (Nat.le_mul_of_pos_right d hj).trans hjd
  have hj5 : j ≤ 5 := (Nat.le_mul_of_pos_left j hd).trans hjd
  -- A straddle at a multiple of `d` puts `n` in `S_n`.
  have hρ (k : ℕ) (hk : d ∣ k) : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ := by
    filter_upwards [h60060] with n hn
    have hd60060 : d ∣ 60060 := by interval_cases d <;> norm_num
    rw [(ZMod.natCast_eq_zero_iff n d).mpr (hd60060.trans hn),
      (ZMod.natCast_eq_zero_iff k d).mpr hk, zero_mul]
  have hhit (k : ℕ) (hk : 2 * j ≤ k) (hdk : d ∣ k)
      (hlo : (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P (67 / 220 - 4 * a) < 1) :
      (k : ℝ) * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * P (67 / 220 - 4 * a) ≤ 1 := by
    by_contra! hhi
    let Γ (n : ℕ) := d * levEndpoint ((y n - x n) / d) (X n).card
    have hLo := (hends k).1.eventually (gt_mem_nhds hlo)
    have hHi := (hends k).2.eventually (lt_mem_nhds hhi)
    have hnpos : ∀ᶠ n in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
    have hEv := ((((hnpos.and hP.omits).and (hρ k hdk)).and (hblock k hk)).and hLo).and hHi
    obtain ⟨n, ⟨⟨⟨⟨⟨hn, hnS⟩, hnr⟩, hnb⟩, hnlower⟩, hnupper⟩⟩ := hEv.exists
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hL : ((k * x n + Γ n : ℕ) : ℝ) / n < 1 := hnlower
    have hU : 1 < ((k * y n : ℕ) : ℝ) / n - (Γ n : ℝ) / n := hnupper
    rw [div_lt_iff₀ hn', one_mul] at hL
    rw [← sub_div, lt_div_iff₀ hn', one_mul] at hU
    have hL' : k * x n + Γ n ≤ n := by exact_mod_cast hL.le
    have hU' : n + Γ n ≤ k * y n := by
      exact_mod_cast (show (n : ℝ) + Γ n ≤ ((k * y n : ℕ) : ℝ) by linarith)
    exact hnS (mem_of_mem_nsmul (fun w hw => (mem_lateDonor.mp hw).2) (hnb n hnr hL' hU'))
  -- The brackets. `L` increases by `d a` per step, starts below `1` and ends above it.
  have hab : a + d * j * P (67 / 220 - 4 * a) ≤ b := by linarith
  have hcross (h₀ N : ℕ) (hh₀ : 2 * j ≤ h₀) (hdh₀ : d ∣ h₀)
      (hL₀ : (h₀ : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P (67 / 220 - 4 * a) < 1)
      (hLN : 1 ≤ ((h₀ + d * N : ℕ) : ℝ) * a + 2 * j * (b - a) -
        j * (j + 1) * d * P (67 / 220 - 4 * a)) :
      ∃ i < N, ((h₀ + d * i : ℕ) : ℝ) * a + 2 * j * (b - a) -
          j * (j + 1) * d * P (67 / 220 - 4 * a) < 1 ∧
        ((h₀ + d * i : ℕ) : ℝ) * a + ((h₀ + d * i : ℕ) - 2 * j) * (b - a) +
          j * (j + 1) * d * P (67 / 220 - 4 * a) ≤ 1 ∧
        1 ≤ ((h₀ + d * (i + 1) : ℕ) : ℝ) * a + 2 * j * (b - a) -
          j * (j + 1) * d * P (67 / 220 - 4 * a) := by
    obtain ⟨i, hi, hlt, hge⟩ := exists_cross
      (fun i => ((h₀ + d * i : ℕ) : ℝ) * a + 2 * j * (b - a) -
        j * (j + 1) * d * P (67 / 220 - 4 * a)) N (by simpa using hL₀) hLN
    exact ⟨i, hi, hlt, hhit _ (by omega) (dvd_add hdh₀ (dvd_mul_right d i)) hlt, hge⟩
  have hbs' : b ≤ 67 / 220 - 4 * a := hbs
  rcases le_total (91 / 1650) a with hpc | hpc
  swap
  · -- Below `91/1650` no bracket survives.
    rw [max_eq_right (by linarith)] at hneed
    exfalso
    interval_cases d <;> interval_cases j <;> first | omega | norm_num at hwLo hwHi hab
    · obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 2 17 (by norm_num) (by norm_num)
        (by norm_num; linarith) (by norm_num; linarith)
      interval_cases i <;> norm_num at hlt hU hge <;> linarith
    · obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 4 15 (by norm_num) (by norm_num)
        (by norm_num; linarith) (by norm_num; linarith)
      interval_cases i <;> norm_num at hlt hU hge <;> linarith
    · obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 6 13 (by norm_num) (by norm_num)
        (by norm_num; linarith) (by norm_num; linarith)
      interval_cases i <;> norm_num at hlt hU hge <;> linarith
    · obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 8 11 (by norm_num) (by norm_num)
        (by norm_num; linarith) (by norm_num; linarith)
      interval_cases i <;> norm_num at hlt hU hge <;> linarith
    · obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 10 9 (by norm_num) (by norm_num)
        (by norm_num; linarith) (by norm_num; linarith)
      interval_cases i <;> norm_num at hlt hU hge <;> linarith
    · obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 2 9 (by norm_num) (by norm_num)
        (by norm_num; linarith) (by norm_num; linarith)
      interval_cases i <;> norm_num at hlt hU hge <;> linarith
    · obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 4 8 (by norm_num) (by norm_num)
        (by norm_num; linarith) (by norm_num; linarith)
      interval_cases i <;> norm_num at hlt hU hge <;> linarith
    · obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 3 6 (by norm_num) (by norm_num)
        (by norm_num; linarith) (by norm_num; linarith)
      interval_cases i <;> norm_num at hlt hU hge <;> linarith
    · obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 4 4 (by norm_num) (by norm_num)
        (by norm_num; linarith) (by norm_num; linarith)
      interval_cases i <;> norm_num at hlt hU hge <;> linarith
    · obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 5 3 (by norm_num) (by norm_num)
        (by norm_num; linarith) (by norm_num; linarith)
      interval_cases i <;> norm_num at hlt hU hge <;> linarith
  · -- Above `91/1650` only `(1, 1, 16)` survives.
    rw [max_eq_left (by linarith)] at hneed
    interval_cases d <;> interval_cases j <;> first | omega | norm_num at hwLo hwHi hab
    · obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 2 17 (by norm_num) (by norm_num)
        (by norm_num; linarith) (by norm_num; linarith)
      by_cases hi14 : i = 14
      · subst hi14
        norm_num at hlt hU hge
        have hXS (n : ℕ) : ∀ w ∈ X n, w ∈ S n := fun w hw => (mem_lateDonor.mp hw).2
        refine ⟨hpc, b, fun n => 1 * levEndpoint ((y n - x n) / 1) (X n).card,
          ⟨hbLim, ?_, ?_, fun h hh => ?_, fun h => ⟨?_, ?_⟩, by linarith, by linarith,
            by linarith, hbs', by linarith, by linarith⟩⟩
        · filter_upwards [hXne] with n hn
          exact ⟨hXS n _ (hXmin n hn).1, hXS n _ (hXmin n hn).2.1⟩
        · filter_upwards [hXne] with n hn z hz hz1 hzE
          exact (Finset.mem_Icc.mp ((hXmin n hn).2.2 (mem_lateDonor.mpr ⟨⟨hz1, hzE⟩, hz⟩))).2
        · filter_upwards [hblock h (by omega)] with n hn z hlo hhi
          exact mem_of_mem_nsmul (hXS n) (hn z (Subsingleton.elim _ _) hlo hhi)
        · convert (hends h).1 using 2
          push_cast
          ring
        · convert (hends h).2 using 2
          push_cast
          ring
      · exfalso
        interval_cases i <;> first | omega | (norm_num at hlt hU hge; linarith)
    all_goals exfalso
    · obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 4 15 (by norm_num) (by norm_num)
        (by norm_num; linarith) (by norm_num; linarith)
      interval_cases i <;> norm_num at hlt hU hge <;> linarith
    · obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 6 13 (by norm_num) (by norm_num)
        (by norm_num; linarith) (by norm_num; linarith)
      interval_cases i <;> norm_num at hlt hU hge <;> linarith
    · obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 8 11 (by norm_num) (by norm_num)
        (by norm_num; linarith) (by norm_num; linarith)
      interval_cases i <;> norm_num at hlt hU hge <;> linarith
    · obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 10 9 (by norm_num) (by norm_num)
        (by norm_num; linarith) (by norm_num; linarith)
      interval_cases i <;> norm_num at hlt hU hge <;> linarith
    · obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 2 9 (by norm_num) (by norm_num)
        (by norm_num; linarith) (by norm_num; linarith)
      interval_cases i <;> norm_num at hlt hU hge <;> linarith
    · obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 4 8 (by norm_num) (by norm_num)
        (by norm_num; linarith) (by norm_num; linarith)
      interval_cases i <;> norm_num at hlt hU hge <;> linarith
    · obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 3 6 (by norm_num) (by norm_num)
        (by norm_num; linarith) (by norm_num; linarith)
      interval_cases i <;> norm_num at hlt hU hge <;> linarith
    · obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 4 4 (by norm_num) (by norm_num)
        (by norm_num; linarith) (by norm_num; linarith)
      interval_cases i <;> norm_num at hlt hU hge <;> linarith
    · obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 5 3 (by norm_num) (by norm_num)
        (by norm_num; linarith) (by norm_num; linarith)
      interval_cases i <;> norm_num at hlt hU hge <;> linarith

end Erdos361.Row3
