module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row13.LargeFinite
import Erdos361.UpperBound.Rows.Row13.LargeLev
import Erdos361.UpperBound.Rows.Row13.LargeLimit
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Large minimum scales for the row 13 quarter bound -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row13

/-- A positive order missing a multiple of thirty is four or at least seven. -/
private theorem index_cases {n e : ℕ} (hn : 30 ∣ n) (he : 0 < e) (hmiss : ¬ e ∣ n) :
    e = 4 ∨ 7 ≤ e := by
  by_contra! h
  have hle : e ≤ 6 := by omega
  have hd : e ∣ 30 := by interval_cases e <;> omega
  exact hmiss (hd.trans hn)

/-- The one-window range left by the parameter-one Lev interval. -/
private theorem profile_le_one_window {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (hs0 : 1 / 3 < s) (hs1 : s < 2 / 5) (ha0 : 1 / 2 - 3 * s / 4 ≤ a)
    (ha1 : a ≤ 1 / 3 - s / 4) (hex : s / 4 < P s) : P s ≤ s / 4 := by
  let x (n : ℕ) := leastPositive (S n)
  let E (n : ℕ) := ⌊s * n⌋₊
  let N (n : ℕ) := semigroupPrefixCard (S n) (E n)
  have hs : 0 ≤ s := by linarith
  have hapos : 0 < a := by linarith
  have hpos := hP.le_atTop (eventually_gt_atTop 0)
  have hxS := (leastPositive_actualPeriod hP hapos).mem
  have hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a) := hP.scale
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (Shared.abs_floor_sub_le hs))
  have hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 (P s)) := hP.tendsto s
  have hNx : ∀ᶠ n in U, x n ≤ E n := by
    filter_upwards [hN.eventually (lt_mem_nhds (show 0 < P s by linarith))] with n hn
    have hmass : 0 < (N n : ℝ) := by
      by_contra! h
      exact hn.not_ge (div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _))
    exact (Shared.leastPositive_le_of_semigroupPrefixCard_pos (Nat.cast_pos.mp hmass)).2
  have hEx := hE.eventually_lt (hx.const_mul 2) (show s < 2 * a by linarith)
  have hbudget := ((hE.const_mul 3).sub hx).eventually (gt_mem_nhds (show 3 * s - a < 1 by linarith))
  let Good (n : ℕ) := 0 < x n ∧ x n ≤ E n ∧ E n < 2 * x n ∧ 3 * E n < n + x n ∧ n ∉ S n ∧ x n ∈ S n
  have hgood : ∀ᶠ n in U, Good n := by
    filter_upwards [hNx, hEx, hbudget, hpos, hP.omits, hS, hxS] with n hn₀ hn₁ hn₂ hn₃ hskip hnS hxn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₃
    have hn₁' : (E n : ℝ) < 2 * x n := by
      exact (div_lt_div_iff_of_pos_right hn').mp (by simpa only [mul_div_assoc'] using hn₁)
    have hn₂' : 3 * (E n : ℝ) < n + x n := by
      rw [mul_div_assoc', ← sub_div, div_lt_iff₀ hn', one_mul] at hn₂
      linarith
    exact ⟨hnS.2, hn₀, by exact_mod_cast hn₁', by exact_mod_cast hn₂', hskip, hxn⟩
  have hQ (n : ℕ) : ∃ e : ℕ, Good n → 0 < e ∧ e ∣ x n ∧ ¬ e ∣ n ∧
        3 * (N n * e) ≤ (e + 1) * x n ∧ N n * e ≤ ((e + 1) / 3) * (E n - x n + e) := by
    by_cases hn : Good n
    · obtain ⟨hx0, hxE, hEx, hb, hmiss, hxn⟩ := hn
      obtain ⟨e, he, hd, hnd, hbound, hphysical⟩ := large_one_window hxn hx0 rfl hmiss hxE hEx hb
      exact ⟨e, fun _ => ⟨he, hd, hnd, hbound, hphysical⟩⟩
    · exact ⟨0, fun h => (hn h).elim⟩
  choose e he using hQ
  have hrows := hgood.mono he
  rcases eventually_const_or_tendsto_atTop U e with ⟨k, hk⟩ | hUnbounded
  · obtain ⟨n, hn, hconst, hsmall⟩ := (hrows.and (hk.and hS)).exists
    rw [hconst] at hn
    have hk0 : 0 < k := hn.1
    have hk4 : 4 ≤ k := by rcases index_cases hsmall.1 hk0 hn.2.2.1 with h | h <;> omega
    have hd : (2 : ℝ) * (((k + 1) / 3 : ℕ) : ℝ) ≤ k := by
      exact_mod_cast (show 2 * ((k + 1) / 3) ≤ k by omega)
    have hE' : Tendsto (fun n => (E n : ℝ) / n - (x n : ℝ) / n + (k : ℝ) / n) U (𝓝 (s - a)) := by
      simpa only [add_zero] using (hE.sub hx).add
        ((tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).mono_left hP.le_atTop)
    have hlim := le_of_tendsto_of_tendsto (hN.const_mul (k : ℝ))
      (hE'.const_mul (((k + 1) / 3 : ℕ) : ℝ)) (by
        filter_upwards [hrows, hk, hgood] with n hn hkn hgn
        rw [hkn] at hn
        have hxE := hgn.2.1
        have hv := hn.2.2.2.2
        rw [← sub_div, ← add_div, mul_div_assoc', mul_div_assoc']
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
        rw [← Nat.cast_sub hxE, ← Nat.cast_add]
        exact_mod_cast (by simpa only [Nat.mul_comm] using hv : k * N n ≤ (k + 1) / 3 * (E n - x n + k)))
    have hsa : 0 ≤ s - a := by linarith
    have hmass : 2 * P s ≤ s - a := by
      have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
      apply le_of_mul_le_mul_left _ hkR
      nlinarith only [hlim, mul_le_mul_of_nonneg_right hd hsa]
    linarith
  · have hu := mass_le_of_unbounded_index (L := 1) hP.le_atTop hN hx hUnbounded (hrows.mono fun n hn => by
      refine ⟨hn.1, ?_⟩
      rw [one_mul]
      exact_mod_cast (show 3 * e n * N n ≤ (e n + 1) * x n by
        simpa only [Nat.mul_assoc, Nat.mul_comm (e n) (N n)] using hn.2.2.2.1))
    linarith

/-- The two-window range left by the parameter-two Lev interval. -/
private theorem profile_le_two_windows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (hs0 : 1 / 3 < s) (hs1 : s < 2 / 5) (ha0 : s / 3 < a) (ha1 : a ≤ 1 / 4 - 3 * s / 8) :
    P s ≤ s / 4 := by
  let x (n : ℕ) := leastPositive (S n)
  let E (n : ℕ) := ⌊s * n⌋₊
  let N (n : ℕ) := semigroupPrefixCard (S n) (E n)
  have hs : 0 ≤ s := by linarith
  have hapos : 0 < a := by linarith
  have hxS := (leastPositive_actualPeriod hP hapos).mem
  have hpos := hP.le_atTop (eventually_gt_atTop 0)
  have hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a) := hP.scale
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (Shared.abs_floor_sub_le hs))
  have hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 (P s)) := hP.tendsto s
  have h2x := (hx.const_mul 2).eventually_lt hE (show 2 * a < s by linarith)
  have h3x := hE.eventually_lt (hx.const_mul 3) (show s < 3 * a by linarith)
  have hbudget := ((hE.const_mul 3).sub (hx.const_mul 2)).eventually
    (gt_mem_nhds (show 3 * s - 2 * a < 1 by linarith only [hs1, ha0]))
  let Good (n : ℕ) := 0 < x n ∧ 2 * x n ≤ E n ∧ E n < 3 * x n ∧
    2 * E n + (E n - x n) < n + x n ∧ n ∉ S n ∧ 30 ∣ n ∧ x n ∈ S n
  have hgood : ∀ᶠ n in U, Good n := by
    filter_upwards [h2x, h3x, hbudget, hpos, hP.omits, hS, hxS] with n h2 h3 hbud hn hmiss hnS hxn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h2' : 2 * x n ≤ E n := by
      have h : 2 * (x n : ℝ) < E n :=
        (div_lt_div_iff_of_pos_right hn').mp (by simpa only [mul_div_assoc'] using h2)
      exact_mod_cast h.le
    have h3' : E n < 3 * x n := by
      have h : (E n : ℝ) < 3 * x n :=
        (div_lt_div_iff_of_pos_right hn').mp (by simpa only [mul_div_assoc'] using h3)
      exact_mod_cast h
    have hb : 3 * E n < n + 2 * x n := by
      rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_lt_iff₀ hn', one_mul] at hbud
      exact_mod_cast (show 3 * (E n : ℝ) < n + 2 * x n by linarith)
    exact ⟨hnS.2, h2', h3', by omega, hmiss, hnS.1, hxn⟩
  have hQ (n : ℕ) : ∃ e i j : ℕ, Good n → 0 < e ∧ e ∣ x n ∧ ¬ e ∣ n ∧ j ≤ i ∧
      2 * i + j ≤ e + 1 ∧ 3 * (N n * e) ≤ 2 * (e + 1) * x n ∧
      N n * e ≤ i * x n + j * (E n - 2 * x n + e) ∧
      (e = 4 → 4 * N n ≤ E n) ∧ (e = 7 → i ≤ 3) := by
    by_cases hn : Good n
    · obtain ⟨hx0, h2, h3, hb, hmiss, hn30, hxn⟩ := hn
      obtain ⟨e, i, j, h⟩ := large_two_windows hxn hx0 rfl hmiss hn30 h2 h3 hb
      exact ⟨e, i, j, fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => (hn h).elim⟩
  choose e i j husing using hQ
  have hrows := hgood.mono husing
  rcases eventually_const_or_tendsto_atTop U e with ⟨k, hk⟩ | hUnbounded
  · obtain ⟨n, hn, hconst, hdiv⟩ := (hrows.and (hk.and hS)).exists
    rw [hconst] at hn
    rcases index_cases hdiv.1 hn.1 hn.2.2.1 with rfl | hk7
    · have hmass := le_of_tendsto_of_tendsto (hN.const_mul 4) hE (by
        filter_upwards [hrows, hk] with n hn hkn
        obtain ⟨-, -, -, -, -, -, -, h4, -⟩ := hn
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (by exact_mod_cast h4 hkn) (Nat.cast_nonneg n))
      linarith
    · have hib : ∀ᶠ n in U, i n ≤ k + 1 := by
        filter_upwards [hrows, hk] with n hn hkn
        have htr := hn.2.2.2.2.1
        omega
      have hjb : ∀ᶠ n in U, j n ≤ k + 1 := by
        filter_upwards [hrows, hib] with n hn hi
        exact hn.2.2.2.1.trans hi
      obtain ⟨I, -, hI⟩ := Shared.boundedEventuallyConst U i _ hib
      obtain ⟨J, -, hJ⟩ := Shared.boundedEventuallyConst U j _ hjb
      obtain ⟨p, hp, hkp, hip, hjp⟩ := (hrows.and (hk.and (hI.and hJ))).exists
      rw [hkp, hip, hjp] at hp
      obtain ⟨-, -, -, hJI, hsum, -, -, -, h7⟩ := hp
      have hE' : Tendsto (fun n => (E n : ℝ) / n - 2 * ((x n : ℝ) / n) + (k : ℝ) / n) U
          (𝓝 (s - 2 * a)) := by
        simpa only [add_zero] using (hE.sub (hx.const_mul 2)).add
          ((tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).mono_left hP.le_atTop)
      have hmass := le_of_tendsto_of_tendsto (hN.const_mul (k : ℝ))
        ((hx.const_mul (I : ℝ)).add (hE'.const_mul (J : ℝ))) (by
          filter_upwards [hrows, hk, hI, hJ, hgood] with n hn hkn hIn hJn hgn
          obtain ⟨-, -, -, -, -, -, hb, -, -⟩ := hn
          rw [hkn, hIn, hJn] at hb
          have hh : (k : ℝ) * N n ≤ (I : ℝ) * x n + (J : ℝ) * ((E n : ℝ) - 2 * x n + k) := by
            have hb' : (N n : ℝ) * k ≤ I * (x n : ℝ) + J * ((E n - 2 * x n + k : ℕ) : ℝ) :=
              by exact_mod_cast hb
            rw [Nat.cast_add, Nat.cast_sub hgn.2.1, Nat.cast_mul, Nat.cast_ofNat, mul_comm (N n : ℝ)] at hb'
            exact hb'
          rw [mul_div_assoc', mul_div_assoc', mul_div_assoc', ← sub_div, ← add_div, mul_div_assoc', ← add_div]
          exact div_le_div_of_nonneg_right hh (Nat.cast_nonneg n))
      exact two_window_rank_bound hk7 hsum hJI h7 ha0.le (by linarith) hs hmass
  · have hu := mass_le_of_unbounded_index (L := 2) hP.le_atTop hN hx hUnbounded (hrows.mono fun n hn => by
      obtain ⟨he, -, -, -, -, hbound, -, -, -⟩ := hn
      refine ⟨he, ?_⟩
      exact_mod_cast (show 3 * e n * N n ≤ 2 * (e n + 1) * x n by
        simpa only [Nat.mul_assoc, Nat.mul_comm (e n) (N n)] using hbound))
    linarith

/-- The translated Lev reduction and three-slot bounds cover every scale above `s/3`. -/
theorem profile_le_large {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (hs0 : 1 / 3 < s) (hs1 : s < 2 / 5) (ha : s / 3 < a) : P s ≤ s / 4 := by
  by_contra! hex
  rcases row13_largeScale_ranges hP hS hs0 hs1 ha.le hex with ⟨hlo, hhi⟩ | hhi
  · exact hex.not_ge (profile_le_one_window hP hS hs0 hs1 hlo hhi hex)
  · exact hex.not_ge (profile_le_two_windows hP hS hs0 hs1 ha hhi)

end Erdos361.Row13
