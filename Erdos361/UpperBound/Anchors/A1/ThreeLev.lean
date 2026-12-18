module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.A1.Three
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Anchor A1 with three windows: the translated Lev intervals

On `19/220 ≤ a ≤ 1/10` the three-window bound leaves `P(c) ≤ a/2 + p` for the prefix mass
`p = P(c - 2a)`. Excess then forces `p > μ - a/2`, and the limiting Lev block of the prefix
`X_n` through `(c - 2a) n` has step `d` and parameter `j` with `d j ≤ 3`. The sumsets `h X_n`
contain lattice intervals with scaled endpoints `L_h < U_h`. A straddle `L_h < 1 < U_h` at a
multiple `h` of `d` puts `n` in `S_n`, so at the last such `h` with `L_h < 1` the bracket
`U_h ≤ 1 ≤ L_{h+d}` holds. Each bracket with the range of `a`, the Lev inequalities and
`b ≤ c - 2a` is a polytope in `(a, p, b)` on which `a/2 + p ≤ 3/55`; `linarith` finds its Farkas
certificate. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.A1

open Shared

/-- Repeated sums of members of a submonoid remain in the submonoid. -/
theorem mem_of_mem_nsmul {S : AddSubmonoid ℕ} {X : Finset ℕ} (hX : ∀ w ∈ X, w ∈ S)
    {k w : ℕ} (hw : w ∈ k • X) : w ∈ S := by
  induction k generalizing w with
  | zero =>
    have hw0 : w = 0 := by simpa using hw
    simp [hw0]
  | succ k ih =>
    rw [succ_nsmul] at hw
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hw
    exact S.add_mem (ih hx) (hX y hy)

/-- A sequence that starts below `1` and ends at or above `1` crosses `1` between two
consecutive terms. -/
theorem exists_cross (L : ℕ → ℝ) (N : ℕ) (h0 : L 0 < 1) (hN : 1 ≤ L N) :
    ∃ i < N, L i < 1 ∧ 1 ≤ L (i + 1) := by
  by_contra h
  push Not at h
  have hlt : ∀ i ≤ N, L i < 1 := by
    intro i hi
    induction i with
    | zero => exact h0
    | succ i ih => exact h i (by omega) (ih (by omega))
  linarith [hlt N le_rfl]

/-- **The translated Lev intervals.** On `19/220 ≤ a ≤ 1/10`, the bound `P(c) ≤ a/2 + P(c - 2a)`
of the three windows leaves no excess at `c = 67/220`. -/
theorem three_lev {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 19 / 220 ≤ a)
    (ha' : a ≤ 1 / 10) (hH : 3 / 55 < P (67 / 220))
    (hZ : windowMass P a (67 / 220) + windowMass P a (67 / 220 - a) ≤ a / 2) : False := by
  classical
  have ha0 : 0 < a := by linarith
  set s : ℝ := 67 / 220 - 2 * a with hs
  have hp : 3 / 55 - a / 2 < P s := by
    unfold windowMass at hZ
    rw [show (67 : ℝ) / 220 - a - a = s by rw [hs]; ring] at hZ
    linarith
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
    Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n))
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
  obtain ⟨d, j, ρ, hd, hj, -, -, -, hwLo, hwHi, hblock, hends⟩ :=
    Shared.levLimitingBlock U X x y (P s) a (b - a) hP.le_atTop
      (hXne.mono fun n hn => hXmin n hn) hXcard hXpos hP.scale hwLim
  -- `d j ≤ 3`, since `d j p ≤ b - a ≤ c - 3a < 4p`.
  have hjd : d * j ≤ 3 := by
    by_contra! h
    have h' : (4 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' hXpos.le]
  have hd3 : d ≤ 3 := (Nat.le_mul_of_pos_right d hj).trans hjd
  have hj3 : j ≤ 3 := (Nat.le_mul_of_pos_left j hd).trans hjd
  -- A straddle at a multiple of `d` puts `n` in `S_n`.
  have hρ (k : ℕ) (hk : d ∣ k) : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ := by
    filter_upwards [h420] with n hn
    have hd420 : d ∣ 420 := by interval_cases d <;> norm_num
    rw [(ZMod.natCast_eq_zero_iff n d).mpr (hd420.trans hn),
      (ZMod.natCast_eq_zero_iff k d).mpr hk, zero_mul]
  have hhit (k : ℕ) (hk : 2 * j ≤ k) (hdk : d ∣ k)
      (hlo : (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P s < 1) :
      (k : ℝ) * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * P s ≤ 1 := by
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
    exact hnS (mem_of_mem_nsmul (fun w hw => (Finset.mem_filter.mp hw).2) (hnb n hnr hL' hU'))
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
    exact ⟨i, hi, hlt, hhit _ (by omega) (dvd_add hdh₀ (dvd_mul_right d i)) hlt, hge⟩
  have hbs' : b ≤ 67 / 220 - 2 * a := hbs
  interval_cases d <;> interval_cases j <;> first | omega | norm_num at hwLo hwHi hab
  · -- `d = 1, j = 1`: `h = 2, …, 11`.
    obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 2 10 (by norm_num) (by norm_num)
      (by norm_num; linarith) (by norm_num; linarith)
    interval_cases i <;> norm_num at hlt hU hge <;> linarith
  · -- `d = 1, j = 2`: `h = 4, …, 11`.
    obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 4 8 (by norm_num) (by norm_num)
      (by norm_num; linarith) (by norm_num; linarith)
    interval_cases i <;> norm_num at hlt hU hge <;> linarith
  · -- `d = 1, j = 3`: `h = 6, …, 11`.
    obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 6 6 (by norm_num) (by norm_num)
      (by norm_num; linarith) (by norm_num; linarith)
    interval_cases i <;> norm_num at hlt hU hge <;> linarith
  · -- `d = 2, j = 1`: `h = 2, 4, …, 10`.
    obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 2 5 (by norm_num) (by norm_num)
      (by norm_num; linarith) (by norm_num; linarith)
    interval_cases i <;> norm_num at hlt hU hge <;> linarith
  · -- `d = 3, j = 1`: `h = 3, 6, 9`.
    obtain ⟨i, hi, hlt, hU, hge⟩ := hcross 3 3 (by norm_num) (by norm_num)
      (by norm_num; linarith) (by norm_num; linarith)
    interval_cases i <;> norm_num at hlt hU hge <;> linarith

/-- **Anchor A1 at `19/220 ≤ a ≤ 6/55`.** -/
theorem three (aLo : ℝ) (haLo : 19 / 220 ≤ aLo) :
    ScaledPrefixBound 420 (67 / 220) (3 / 55) aLo (6 / 55) :=
  scaledPrefixBound_of_profiles fun U S P a hP hS _ haLo' haHi hlt => by
    have h420 : ∀ᶠ n in U, 420 ∣ n := hS.mono fun _ h => h.1
    have hZ := three_window hP h420 (by linarith) haHi hlt
    rcases le_or_gt a (1 / 10) with h | h
    · exact three_lev hP h420 (by linarith) h hlt hZ
    · exact absurd ((three_high (1 / 10) le_rfl).profile_le hP hS h.le haHi) (not_le.mpr hlt)

end Erdos361.A1
