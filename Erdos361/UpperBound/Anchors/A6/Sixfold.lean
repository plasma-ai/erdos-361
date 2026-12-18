module

public import Erdos361.UpperBound.General.ShortDonor
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row18.Sixfold
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Anchor A6: the sixfold short donor on multiples of 420

This is `Row18.sixfold_le` on multiples of 420 and for a prefix of any difference step `d`. Let
the prefix through `c` have width `c - a < a/2` above the least positive member `x`, and let its
sixfold sum miss the target, `6c < 1 + a`. Kneser's theorem for the sixfold projection modulo
`x` gives a stabilizer quotient of order `e ∤ n`, so `e ≥ 8`, with at most `(e + 4)/6` labels.

- A bounded order charges each label its width per step `e`, so `4P(c) ≤ c - a`.
- At an unbounded order, the double has at most `(e + 1) x/(3e)` residues and injects modulo
  `x`, and the limiting Freiman bound for step `d` gives `min(3P(c), P(c) + w/d) ≤ a/3` for the
  span `w`. -/

@[expose] public section

open Filter Topology

open scoped Pointwise

namespace Erdos361.A6

open Shared

/-- Two naturals in `[2x, 3x)` with the same residue modulo `x` are equal. -/
private theorem eq_of_natCast_eq_of_window {x z z' : ℕ} (hz : 2 * x ≤ z) (hz' : 2 * x ≤ z')
    (hzx : z < 3 * x) (hzx' : z' < 3 * x) (h : (z : ZMod x) = z') : z = z' := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hz
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hz'
  have hv := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
  rw [show 2 * x + u = u + x * 2 by ring, show 2 * x + v = v + x * 2 by ring,
    Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hv
  omega

/-- **Physical count.** Each label of the support has at most one member per step `e` in
`[x, E]`, where `x` is the least positive member. -/
private theorem prefixCard_mul_le {S : AddSubmonoid ℕ} {y E e : ℕ} (he : 0 < e) (hey : e ∣ y) :
    semigroupPrefixCard S E * e ≤
      (Row13.largeSupport S y E e).card * (E - leastPositive S + e) := by
  classical
  let C := Row13.largeSupport S y E e
  let X := prefixMembers S E
  have hX : ∀ z ∈ X, (z : ZMod e) ∈ C := fun z hz =>
    Finset.mem_image.mpr ⟨(z : ZMod y), natCast_mem_rowResidues (mem_prefixMembers.mp hz).2
      (mem_prefixMembers.mp hz).1.2, ZMod.cast_natCast hey z⟩
  rw [← card_prefixMembers]
  change X.card * e ≤ C.card * _
  rw [Finset.card_eq_sum_card_fiberwise hX, Finset.sum_mul]
  have hf (r : ZMod e) (_ : r ∈ C) :
      (X.filter (fun z : ℕ => (z : ZMod e) = r)).card * e ≤ E - leastPositive S + e := by
    rw [Nat.mul_comm]
    apply card_mul_le_of_same_label he _ r
    intro z hz
    obtain ⟨hzX, hzr⟩ := Finset.mem_filter.mp hz
    exact ⟨leastPositive_le_of_mem_prefixMembers hzX, (mem_prefixMembers.mp hzX).1.2, hzr⟩
  simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] using Finset.sum_le_sum hf

/-- **The sixfold short donor on multiples of 420.** On multiples of 420, a standing profile of
scale `a > 0` and a cutoff `c` with `a ≤ c`, `2c < 3a`, `6c < 1 + a` and `P(c) > 0`, whose
prefix runs from the least positive member to members `y n` of scale `b ≤ c` with difference
step `d`, has `4P(c) ≤ c - a` or `min(3P(c), P(c) + (b - a)/d) ≤ a/3`. -/
theorem sixfold_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a b c : ℝ}
    {d : ℕ} {y : ℕ → ℕ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 0 < a) (hac : a ≤ c) (hbc : b ≤ c) (hinj : 2 * c < 3 * a) (h6 : 6 * c < 1 + a)
    (hm : 0 < P c) (hd : 1 ≤ d)
    (hwLim : Tendsto (fun n => ((y n - leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (b - a)))
    (hblock : ∀ᶠ n in U, y n ∈ prefixMembers (S n) ⌊c * n⌋₊ ∧
      differenceStep (prefixMembers (S n) ⌊c * n⌋₊) (leastPositive (S n)) = d ∧
      leastPositive (S n) ∈ prefixMembers (S n) ⌊c * n⌋₊ ∧
      prefixMembers (S n) ⌊c * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n)) :
    4 * P c ≤ c - a ∨ min (3 * P c) (P c + (b - a) / d) ≤ a / 3 := by
  classical
  let x (n : ℕ) := leastPositive (S n)
  let E (n : ℕ) := ⌊c * n⌋₊
  let X (n : ℕ) := prefixMembers (S n) (E n)
  let N (n : ℕ) := semigroupPrefixCard (S n) (E n)
  have hc : 0 ≤ c := by linarith
  have hpos := hP.le_atTop (eventually_gt_atTop 0)
  have hxP := leastPositive_actualPeriod hP ha
  have hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a) := hP.scale
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 c) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (Shared.abs_floor_sub_le hc))
  have hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 (P c)) := hP.tendsto c
  have hzero : ∀ r : ℝ, Tendsto (fun m : ℕ => r / m) U (𝓝 0) := fun r =>
    (tendsto_const_div_atTop_nhds_zero_nat r).mono_left hP.le_atTop
  have hxpos := hx.eventually (lt_mem_nhds ha)
  have hbudget := ((hE.const_mul 6).sub hx).eventually
    (gt_mem_nhds (show 6 * c - a < 1 by linarith))
  have hspan := ((hwLim.const_mul 2).sub hx).eventually
    (gt_mem_nhds (show 2 * (b - a) - a < 0 by linarith))
  let Good (n : ℕ) := 0 < x n ∧ 6 * E n < n + x n ∧ n ∉ S n ∧ x n ∈ S n ∧
    2 * (y n - x n) < x n ∧ x n ∈ X n ∧ X n ⊆ Finset.Icc (x n) (y n)
  have hgood : ∀ᶠ n in U, Good n := by
    filter_upwards [hxpos, hbudget, hspan, hpos, hP.omits, hxP.mem, hblock] with n hn₁ hn₂ hn₃
      hn₄ hskip hxn hbl
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₄
    have hx0 : 0 < x n := by
      have : (0 : ℝ) < x n := by
        by_contra! h
        exact hn₁.not_ge (div_nonpos_of_nonpos_of_nonneg h hn'.le)
      exact_mod_cast this
    have hb : 6 * E n < n + x n := by
      rw [mul_div_assoc', ← sub_div, div_lt_iff₀ hn', one_mul] at hn₂
      exact_mod_cast (show 6 * (E n : ℝ) < n + x n by linarith)
    have hs : 2 * (y n - x n) < x n := by
      rw [mul_div_assoc', ← sub_div, div_lt_iff₀ hn', zero_mul] at hn₃
      exact_mod_cast (show 2 * ((y n - x n : ℕ) : ℝ) < x n by linarith)
    exact ⟨hx0, hb, hskip, hxn, hs, hbl.2.2.1, hbl.2.2.2⟩
  have hchoice (n : ℕ) : ∃ e : ℕ, Good n → 0 < e ∧ ¬ e ∣ n ∧
      6 * N n * e ≤ (e + 4) * (E n - x n + e) ∧ 3 * e * (X n + X n).card ≤ (e + 1) * x n := by
    by_cases hn : Good n
    · obtain ⟨hx0, hb, hmiss, hxn, hs, hxX, hXI⟩ := hn
      obtain ⟨e, he, hex, hen, hC6, hRR⟩ := Row18.sixfold_projection hxn hx0 hmiss hb
      have hphys := prefixCard_mul_le (S := S n) (E := E n) he hex
      -- The physical double injects modulo `x`.
      have hXX : (X n + X n).card ≤
          (rowResidues (S n) (x n) (E n) + rowResidues (S n) (x n) (E n)).card := by
        have hwin (z : ℕ) (hz : z ∈ X n + X n) : 2 * x n ≤ z ∧ z < 3 * x n := by
          obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
          have hu' := Finset.mem_Icc.mp (hXI hu)
          have hv' := Finset.mem_Icc.mp (hXI hv)
          omega
        refine Finset.card_le_card_of_injOn (fun z : ℕ => (z : ZMod (x n))) ?_ ?_
        · intro z hz
          obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
          have hu' := mem_prefixMembers.mp hu
          have hv' := mem_prefixMembers.mp hv
          change ((u + v : ℕ) : ZMod (x n)) ∈ _
          rw [Nat.cast_add]
          exact Finset.add_mem_add (natCast_mem_rowResidues hu'.2 hu'.1.2)
            (natCast_mem_rowResidues hv'.2 hv'.1.2)
        · intro z hz z' hz' hzz
          have h₁ := hwin z (Finset.mem_coe.mp hz)
          have h₂ := hwin z' (Finset.mem_coe.mp hz')
          exact eq_of_natCast_eq_of_window h₁.1 h₂.1 h₁.2 h₂.2 hzz
      refine ⟨e, fun _ => ⟨he, hen, ?_, ?_⟩⟩
      · calc 6 * N n * e = 6 * (semigroupPrefixCard (S n) (E n) * e) := by ring
          _ ≤ 6 * ((Row13.largeSupport (S n) (x n) (E n) e).card * (E n - x n + e)) :=
              Nat.mul_le_mul_left 6 hphys
          _ = (6 * (Row13.largeSupport (S n) (x n) (E n) e).card) * (E n - x n + e) := by ring
          _ ≤ (e + 4) * (E n - x n + e) := Nat.mul_le_mul_right _ hC6
      · exact (Nat.mul_le_mul_left _ hXX).trans hRR
    · exact ⟨0, fun h => (hn h).elim⟩
  choose e he using hchoice
  have hrows := hgood.mono he
  by_cases hbdd : ∃ B : ℕ, ∀ᶠ n in U, e n ≤ B
  · -- A bounded order: at most `(k + 4)/6` labels, each charged its width per step `k ≥ 8`.
    left
    obtain ⟨B, hB⟩ := hbdd
    obtain ⟨k, -, hk⟩ := Shared.boundedEventuallyConst U e B hB
    obtain ⟨n, hn, hconst, h420n⟩ := (hrows.and (hk.and h420)).exists
    rw [hconst] at hn
    have hk0 : 0 < k := hn.1
    have hk8 : 8 ≤ k := by
      by_contra! h
      have hnk := hn.2.1
      interval_cases k <;> omega
    have hE' : Tendsto (fun n => (E n : ℝ) / n - (x n : ℝ) / n + (k : ℝ) / n) U (𝓝 (c - a)) := by
      simpa only [add_zero] using (hE.sub hx).add (hzero k)
    have hlim := le_of_tendsto_of_tendsto (hN.const_mul (6 * (k : ℝ)))
      (hE'.const_mul ((k : ℝ) + 4)) (by
        filter_upwards [hrows, hk, hgood] with n hn hkn hgn
        rw [hkn] at hn
        have hxE : x n ≤ E n := (mem_prefixMembers.mp hgn.2.2.2.2.2.1).1.2
        have hv := hn.2.2.1
        rw [← sub_div, ← add_div, mul_div_assoc', mul_div_assoc']
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
        rw [← Nat.cast_sub hxE, ← Nat.cast_add]
        exact_mod_cast (by simpa only [Nat.mul_comm, Nat.mul_left_comm] using hv :
          6 * k * N n ≤ (k + 4) * (E n - x n + k)))
    have hkR : (8 : ℝ) ≤ k := by exact_mod_cast hk8
    have h₁ := mul_le_mul_of_nonneg_right hkR (show (0 : ℝ) ≤ c - a by linarith)
    by_contra! hlt
    have h₂ := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < k by linarith)
    linarith
  · -- An unbounded order: the double has at most `x/3` residues, and Freiman bounds it below.
    right
    have hUnbounded : Tendsto e U atTop := tendsto_atTop.mpr fun B =>
      (Ultrafilter.eventually_not.mpr fun hB => hbdd ⟨B, hB⟩).mono fun _ hn => (lt_of_not_ge hn).le
    have hXXle (n : ℕ) : ∀ z ∈ X n + X n, z ≤ 2 * E n := fun z hz => by
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
      have := (mem_prefixMembers.mp hu).1.2
      have := (mem_prefixMembers.mp hv).1.2
      omega
    obtain ⟨q, -, -, hq⟩ := Shared.boundedTendsto U (fun n => ((X n + X n).card : ℝ) / n) 0
      (2 * c + 1) (by
        filter_upwards [hpos] with n hn
        have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hcard : ((X n + X n).card : ℝ) ≤ 2 * E n + 1 := by
          have h := Finset.card_le_card (fun z hz => Finset.mem_range.mpr
            (Nat.lt_succ_of_le (hXXle n z hz)) : X n + X n ⊆ Finset.range (2 * E n + 1))
          rw [Finset.card_range] at h
          exact_mod_cast h
        have hEn : (E n : ℝ) ≤ c * n := Nat.floor_le (by positivity)
        refine ⟨by positivity, (div_le_iff₀ (by linarith)).mpr ?_⟩
        nlinarith)
    have hfr := Shared.limitingFreiman U X d (P c) (b - a) q x y (by
      filter_upwards [hblock] with n hn
      exact ⟨hn.2.2.1, hn.1, hn.2.2.2, hn.2.1⟩) hd hP.le_atTop hN hm hwLim hq
    have hrecip : Tendsto (fun n => (1 : ℝ) / e n) U (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp hUnbounded
    have hlim : Tendsto (fun n => (x n : ℝ) / n * ((1 + 1 / (e n : ℝ)) / 3)) U (𝓝 (a / 3)) := by
      rw [show a / 3 = a * ((1 + 0) / 3) by ring]
      exact hx.mul ((hrecip.const_add 1).div_const 3)
    have hle := le_of_tendsto_of_tendsto hq hlim (by
      filter_upwards [hrows, hpos] with n hn hn0
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
      have he' : (0 : ℝ) < e n := Nat.cast_pos.mpr hn.1
      have hq' : 3 * (e n : ℝ) * (X n + X n).card ≤ (e n + 1) * x n := by
        exact_mod_cast hn.2.2.2
      calc ((X n + X n).card : ℝ) / n ≤ ((e n + 1) * x n / (3 * e n)) / n := by
            apply div_le_div_of_nonneg_right _ hn'.le
            apply (le_div_iff₀ (by positivity)).mpr
            nlinarith only [hq']
        _ = _ := by field_simp)
    linarith

end Erdos361.A6
