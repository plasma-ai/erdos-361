module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.A1.Labels
import Erdos361.UpperBound.Anchors.A1.SixIndex
import Erdos361.UpperBound.Anchors.A1.Sixfold
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row3.Doubled
import Erdos361.UpperBound.Rows.Row3.Doubling
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-! # Row 3: double growth on the short sample

On `1099/20000 ≤ a ≤ 24/385`, excess `P(c) > μ` at `c = 67/220` on multiples of `60060` forces
the doubled projection at `q = t₃ - δ` to grow, `Z(2q) ≥ 2 Z(q)`. With `z₁ ≤ a/4`,
`z₁ + Z(2q) ≤ a/2` and `z₀ + z₂ ≤ a/2` this gives `P(c) ≤ 7a/8 + δ + P(t₄)`, which is at most
`μ` on `[c/5, 24/385]` (`late_double`).

A fixed order `e` with `j = |B|` labels gives `(1)`:
`P(c) ≤ a/2 + min(a/4, a/2 - (2j - 1)a/e) + j(q - a)/e + δ`. Comparing `j/e` with the switch
point `1/8 + 1/(2e)` bounds every order `e ≥ 31`. Below `31`, the two sides of the switch need
only the largest `j ≤ (e + 4)/8` and the least `j` above it (`doubleSidesA`, `doubleSidesB`).
The exceptions `(8, 2)` and `(9, 2)` have the target in `6B`, which is filled from
`6q - a < 1`. At `(19, 3)` the bound `(1)` holds through `c/5`; above it the target lies in
`9B = ZMod 19` but not in `8B`, which is filled from `8q - a`, so some label `r₀ ∈ B` with
`b - r₀ ∈ 8B` has no members below `1 - 8q + a`. -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row3

open Shared A1

/-- **Tails of multiples**. If every label of `B + B` is filled from each
`H₀ > 2q - a` and each label of `B` has a member through `q n`, then every label of `(k + 2)B` is
filled from each `H₀ > (k + 2) q - a`, for `0 ≤ a ≤ 2q`. -/
theorem nsmul_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {e : ℕ} {B : Finset (ZMod e)}
    {a q : ℝ} (ha : 0 ≤ a) (hqa : a ≤ 2 * q)
    (htail : ∀ H₀, 2 * q - a < H₀ →
      ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ B + B → H₀ * n ≤ y → y ∈ S n)
    (hrep : ∀ᶠ n : ℕ in U, ∀ r ∈ B, ∃ z ∈ S n, (z : ℝ) ≤ q * n ∧ (z : ZMod e) = r) (k : ℕ) :
    ∀ H₀, (k + 2) * q - a < H₀ →
      ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ (k + 2) • B → H₀ * n ≤ y → y ∈ S n := by
  induction k with
  | zero =>
    intro H₀ hH₀
    simpa [two_nsmul] using htail H₀ (by simpa using hH₀)
  | succ k ih =>
    intro H₀ hH₀
    push_cast at hH₀
    have hq0 : 0 ≤ q := by linarith
    have hkq : 0 ≤ (k : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq0
    filter_upwards [ih (H₀ - q) (by linarith), hrep] with n hn hrepn y hy hyH
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, succ_nsmul] at hy
    obtain ⟨ℓ, hℓ, r, hr, hy'⟩ := Finset.mem_add.mp hy
    obtain ⟨z, hzS, hzq, hzr⟩ := hrepn r hr
    -- A member `z` of label `r` through `q n` leaves `y - z` of label `ℓ` above `(H₀ - q) n`.
    have hqH : q * n ≤ H₀ * n := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have hzy : z ≤ y := by exact_mod_cast hzq.trans (hqH.trans hyH)
    have hmem := hn (y - z) (by rw [Nat.cast_sub hzy, hzr, ← hy', add_sub_cancel_right]; exact hℓ)
      (by rw [Nat.cast_sub hzy]; linarith)
    rw [← Nat.sub_add_cancel hzy]
    exact (S n).add_mem hmem hzS

/-- A target of order dividing `2` modulo `8` outside `2{0, r}` lies in `6{0, r}`. -/
theorem eight_six : ∀ r b : ZMod 8, r ≠ 0 → 2 * b = 0 →
    b ∉ ({0, r} + {0, r} : Finset (ZMod 8)) → b ∈ 6 • ({0, r} : Finset (ZMod 8)) := by
  decide +kernel

/-- Negative fixture for `eight_six`: three copies do not suffice. -/
theorem eight_six_sharp : decide (∀ r b : ZMod 8, r ≠ 0 → 2 * b = 0 →
    b ∉ ({0, r} + {0, r} : Finset (ZMod 8)) → b ∈ 3 • ({0, r} : Finset (ZMod 8))) = false := by
  decide +kernel

/-- The orders `e < 31` with `e ∤ 60060` and the largest label count `(e + 4)/8` with
`8j ≤ e + 4`. -/
def doubleSidesA : Finset (ℕ × ℕ) :=
  {(8, 1), (9, 1), (16, 2), (17, 2), (18, 2), (19, 2), (23, 3), (24, 3), (25, 3), (27, 3),
    (29, 4)}

/-- The orders `e < 31` with `e ∤ 60060` and the least label count with `8j > e + 4`, past the
exceptions `(8, 2)`, `(9, 2)` and `(19, 3)`. -/
def doubleSidesB : Finset (ℕ × ℕ) :=
  {(8, 3), (9, 3), (16, 3), (17, 3), (18, 3), (19, 4), (23, 4), (24, 4), (25, 4), (27, 4),
    (29, 5)}

/-- The side counts of the orders below `31`. -/
theorem double_tables : ∀ e < 31, 0 < e → ¬e ∣ 60060 → (e, (e + 4) / 8) ∈ doubleSidesA ∧
    (e, (e + 4) / 8 + if e = 8 ∨ e = 9 ∨ e = 19 then 2 else 1) ∈ doubleSidesB := by
  intro e he31 he0 he6
  interval_cases e <;> first | decide | (norm_num at he6)

/-- Negative fixture for `double_tables`: the order `29` needs its row. -/
theorem double_tables_sharp :
    ¬29 ∣ 60060 ∧ (29, (29 + 4) / 8) ∉ doubleSidesA.erase (29, 4) := by
  decide +kernel

/-- **The small orders of `(1)`**. Below the order `31`, the bound `(1)`
follows from the side counts of `doubleSidesA` and `doubleSidesB`: the cap `X ≤ a/4` with at most
`(e + 4)/8` labels, or the doubled bound `X ≤ a/2 - (2j - 1)a/e` with more. -/
theorem double_fin {a q δ X Y Pq : ℝ} {e j : ℕ} (he : 0 < e) (he31 : e < 31)
    (he6 : ¬e ∣ 60060) (hj : 1 ≤ j) (hex : ¬((e = 8 ∨ e = 9 ∨ e = 19) ∧ j = (e + 4) / 8 + 1))
    (hqa : a ≤ q) (hq2a : q - a ≤ 2 * a)
    (hA : ∀ p ∈ doubleSidesA, (3 * a / 4 + δ - 3 / 55) * p.1 + p.2 * (q - a) ≤ 0)
    (hB : ∀ p ∈ doubleSidesB, (a + δ - 3 / 55) * p.1 + a - p.2 * (2 * a - (q - a)) ≤ 0)
    (hX : X ≤ a / 4) (hXY : X + Y ≤ a / 2) (hY : ((2 * j - 1 : ℕ) : ℝ) * a ≤ e * Y)
    (hPq : Pq * e ≤ j * (q - a)) : a / 2 + X + Pq + δ ≤ 3 / 55 := by
  obtain ⟨hTA, hTB⟩ := double_tables e he31 he he6
  have hepos : (0 : ℝ) < e := by exact_mod_cast he
  have hY' : (2 * j - 1 : ℝ) * a ≤ e * Y := by
    rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hY
  by_contra! hcon
  have hcon' := mul_lt_mul_of_pos_left hcon hepos
  rcases le_or_gt (8 * j) (e + 4) with hside | hside
  · -- `8j ≤ e + 4`: the cap `a/4` and at most `(e + 4)/8` labels.
    have hjJ : (j : ℝ) ≤ ((e + 4) / 8 : ℕ) := by exact_mod_cast (show j ≤ (e + 4) / 8 by omega)
    have h := hA _ hTA
    have h₁ := mul_le_mul_of_nonneg_right hjJ (sub_nonneg.mpr hqa)
    have h₂ := mul_le_mul_of_nonneg_left hX hepos.le
    simp only at h
    nlinarith
  · -- `8j > e + 4`: the doubled bound and at least the side count of `doubleSidesB`.
    have hjK : (((e + 4) / 8 + if e = 8 ∨ e = 9 ∨ e = 19 then 2 else 1 : ℕ) : ℝ) ≤ j := by
      have : (e + 4) / 8 + (if e = 8 ∨ e = 9 ∨ e = 19 then 2 else 1) ≤ j := by
        split_ifs with h89 <;> omega
      exact_mod_cast this
    have h := hB _ hTB
    have h₁ := mul_le_mul_of_nonneg_right hjK (by linarith : (0 : ℝ) ≤ 2 * a - (q - a))
    have h₂ := mul_le_mul_of_nonneg_left hXY hepos.le
    simp only at h
    nlinarith

/-- **Double growth**. On `1099/20000 ≤ a` with excess at `c = 67/220`,
let `a ≤ q ≤ t₃` with `2(t₁ + 2q) ≤ 1 + a` and `6q - a < 1`, and let `(1)` hold at the orders
`e ≥ 31`, at the side counts, and at `(19, 3)`, either directly or through the label `r₀`. Then
`Z(2q) ≥ 2 Z(q)`. -/
theorem double_core {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a q : ℝ}
    (hP : StandingProfile U S P a) (h60060 : ∀ᶠ n in U, 60060 ∣ n) (ha : 1099 / 20000 ≤ a)
    (hH : 3 / 55 < P (67 / 220)) (hqa : a ≤ q) (hq3 : q ≤ 67 / 220 - 3 * a)
    (hq2 : 2 * (67 / 220 - a + 2 * q) ≤ 1 + a) (hq6 : 6 * q - a < 1) (hwa : q - a ≤ 2 * a)
    (hlarge : 3 * a / 4 + (q - a) * (1 / 8 + 1 / 62) + (67 / 220 - 3 * a - q) ≤ 3 / 55)
    (hA : ∀ p ∈ doubleSidesA,
      (3 * a / 4 + (67 / 220 - 3 * a - q) - 3 / 55) * p.1 + p.2 * (q - a) ≤ 0)
    (hB : ∀ p ∈ doubleSidesB,
      (a + (67 / 220 - 3 * a - q) - 3 / 55) * p.1 + a - p.2 * (2 * a - (q - a)) ≤ 0)
    (h19 : a / 2 + 9 * a / 38 + 3 * (q - a) / 19 + (67 / 220 - 3 * a - q) ≤ 3 / 55 ∨
      8 * q - a + 1 / 1000 < 1 ∧ a / 2 + 9 * a / 38 +
        (2 * (q - a) + max 0 (9 * q - a + 1 / 1000 - 1)) / 19 + (67 / 220 - 3 * a - q) ≤
          3 / 55) :
    2 * windowMass P a q ≤ windowMass P a (2 * q) := by
  have ha0 : 0 < a := by linarith
  have hl := hP.le_atTop
  have hpair := doubledPair U S P a hP h60060 ha hH
  -- The prefix is three windows and the prefix through `t₃`.
  have htel : P (67 / 220) = windowMass P a (67 / 220) + windowMass P a (67 / 220 - a) +
      windowMass P a (67 / 220 - 2 * a) + P (67 / 220 - 3 * a) := by
    simp only [windowMass]
    rw [show (67 : ℝ) / 220 - a - a = 67 / 220 - 2 * a by ring,
      show (67 : ℝ) / 220 - 2 * a - a = 67 / 220 - 3 * a by ring]
    ring
  have hz1 := hpair (67 / 220 - a) (67 / 220 - a) (by linarith) (by linarith) (by linarith)
  have hz02 := hpair (67 / 220) (67 / 220 - 2 * a) (by norm_num) (by linarith) (by linarith)
  have hz1w := hpair (67 / 220 - a) (2 * q) (by linarith) (by linarith) hq2
  have hstrip := profile_sub_le hP.toIsProfile hq3
  rcases doubled_dichotomy (q := q) hP ha0 h60060 (by linarith) (by linarith) with hgrow |
    ⟨e, B, he, he60060, h0B, hw, hprefix, hmiss, htail, hlab, hrep⟩
  · exact hgrow
  exfalso
  have hPq := hprefix q hqa le_rfl
  have hj : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, h0B⟩
  have hepos : (0 : ℝ) < e := by exact_mod_cast he
  have : NeZero e := ⟨he.ne'⟩
  rcases le_or_gt 31 e with he31 | he31
  · -- Orders `e ≥ 31`: compare `ρ = |B|/e` with the switch point `1/8 + η/2`.
    have he31' : (31 : ℝ) ≤ e := by exact_mod_cast he31
    set ρ := (B.card : ℝ) / e with hρ
    set η := (1 : ℝ) / e with hη
    have hη31 : η ≤ 1 / 31 := one_div_le_one_div_of_le (by norm_num) he31'
    have hρq : P q ≤ ρ * (q - a) := by
      rw [hρ, div_mul_eq_mul_div, le_div_iff₀ hepos]
      linarith
    have hw' : (2 * ρ - η) * a ≤ windowMass P a (2 * q) := by
      have hcast : ((2 * B.card - 1 : ℕ) : ℝ) = 2 * B.card - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [hcast] at hw
      have heq : (2 * ρ - η) * a = (2 * B.card - 1) * a / e := by
        rw [hρ, hη]
        field_simp
      rw [heq, div_le_iff₀ hepos]
      linarith
    have hqa' : 0 ≤ q - a := by linarith
    have h2 : η * (q - a) ≤ 1 / 31 * (q - a) := mul_le_mul_of_nonneg_right hη31 hqa'
    rcases le_or_gt (2 * ρ - η) (1 / 4) with hcase | hcase
    · have h1 : ρ * (q - a) ≤ (1 / 4 + η) / 2 * (q - a) :=
        mul_le_mul_of_nonneg_right (by linarith) hqa'
      linarith
    · have h1 : (1 / 4 + η) / 2 * (2 * a - (q - a)) ≤ ρ * (2 * a - (q - a)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
  by_cases h89 : (e = 8 ∨ e = 9) ∧ B.card = 2
  · -- Orders `8` and `9` with `B = {0, r}`: the target lies in `6B`, filled from `6q - a < 1`.
    obtain ⟨he89, hB2⟩ := h89
    obtain ⟨r, hr0, rfl⟩ : ∃ r, r ≠ 0 ∧ B = {0, r} := by
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hB2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0B
      rcases h0B with rfl | rfl
      · exact ⟨v, Ne.symm huv, rfl⟩
      · exact ⟨u, huv, Finset.pair_comm _ _⟩
    have h6 := nsmul_tail ha0.le (by linarith) htail hrep 4 1 (by push_cast; linarith)
    have htarget : ∀ᶠ n : ℕ in U, (n : ZMod e) ∈ 6 • ({0, r} : Finset (ZMod e)) := by
      filter_upwards [h60060, hmiss] with n hn hnB
      rcases he89 with rfl | rfl
      · refine eight_six r _ hr0 ?_ hnB
        have h : ((2 * n : ℕ) : ZMod 8) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
          ((by norm_num : 8 ∣ 2 * 60060).trans (mul_dvd_mul_left 2 hn))
        push_cast at h
        exact h
      · refine A1.nine r _ hr0 ?_
        have h : ((3 * n : ℕ) : ZMod 9) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
          ((by norm_num : 9 ∣ 3 * 60060).trans (mul_dvd_mul_left 3 hn))
        push_cast at h
        exact h
    obtain ⟨n, hn, htn, hnS⟩ := (h6.and (htarget.and hP.omits)).exists
    exact hnS (hn n (by rw [show (4 : ℕ) + 2 = 6 from rfl]; exact htn) (by simp))
  by_cases h193 : e = 19 ∧ B.card = 3
  · -- Order `19` with three labels.
    obtain ⟨rfl, hB3⟩ := h193
    rw [hB3] at hw hPq
    norm_num at hw hPq
    rcases h19 with h19 | ⟨h8q, h19⟩
    · linarith
    -- The target misses `8B`, filled from `H₀ = 8q - a + 1/1000 < 1`.
    have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
    have h8 := nsmul_tail ha0.le (by linarith) htail hrep 6 (8 * q - a + 1 / 1000)
      (by push_cast; linarith)
    obtain ⟨b, hb⟩ := exists_eventually_eq_of_finite U (fun n => (n : ZMod 19))
    have hb8 : b ∉ 8 • B := by
      intro hb8
      obtain ⟨n, hn, hbn, hnS⟩ := (h8.and (hb.and hP.omits)).exists
      refine hnS (hn n (by rw [hbn, show (6 : ℕ) + 2 = 8 from rfl]; exact hb8) ?_)
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    -- Cauchy–Davenport fills `9B`, so `b - r₀ ∈ 8B` for some `r₀ ∈ B`.
    have hfull : 9 • B = Finset.univ := by
      have hcd := cauchyDavenportMulti 19 9 (fun _ => B) (by norm_num) fun _ => ⟨0, h0B⟩
      rw [sumFinset_const] at hcd
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hB3, smul_eq_mul] at hcd
      have hle := Finset.card_le_univ (9 • B)
      rw [ZMod.card] at hle
      exact Finset.eq_univ_of_card _ (by rw [ZMod.card]; omega)
    obtain ⟨s, hs, r₀, hr₀, hsr⟩ := Finset.mem_add.mp
      (show b ∈ 8 • B + B by rw [← succ_nsmul, hfull]; exact Finset.mem_univ b)
    -- The members of label `r₀` lie above `(1 - H₀) n`.
    have hlow₀ : ∀ᶠ n : ℕ in U, ∀ z ∈ S n, 1 ≤ z → (z : ZMod 19) = r₀ →
        (1 - (8 * q - a + 1 / 1000)) * n ≤ z := by
      filter_upwards [h8, hb, hP.omits] with n hn hbn hnS z hz _ hzr
      by_contra! hlt
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hzn : z ≤ n := by
        have : (z : ℝ) ≤ n := by nlinarith
        exact_mod_cast this
      apply hnS
      have hmem := hn (n - z)
        (by rw [Nat.cast_sub hzn, hbn, hzr, ← hsr, add_sub_cancel_right,
          show (6 : ℕ) + 2 = 8 from rfl]; exact hs)
        (by rw [Nat.cast_sub hzn]; linarith)
      have h := (S n).add_mem hmem hz
      rwa [Nat.sub_add_cancel hzn] at h
    -- Count the prefix through `q` by labels.
    have hq0 : 0 ≤ q := by linarith
    have hcount := prefix_le_of_labels hP (fun n => ⌊q * n⌋₊)
      (tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le hq0))) B
      (by
        filter_upwards [hlab] with n hn z hz _ hzE
        exact hn z hz ((Nat.cast_le.mpr hzE).trans (Nat.floor_le (by positivity))))
      (fun r n => if r = r₀ then (1 - (8 * q - a + 1 / 1000)) * n else leastPositive (S n))
      (fun r => if r = r₀ then 1 - (8 * q - a + 1 / 1000) else a)
      (fun r => by
        by_cases hr : r = r₀
        · simp only [hr, ↓reduceIte]
          exact tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
        · simp only [hr, ↓reduceIte]
          exact hP.scale)
      (fun r => by
        by_cases hr : r = r₀
        · simp only [hr, ↓reduceIte]
          exact hlow₀
        · simp only [hr, ↓reduceIte]
          exact Eventually.of_forall fun n z hz h1 _ => by
            exact_mod_cast (Nat.sInf_le ⟨h1, hz⟩ : leastPositive (S n) ≤ z))
    have hsum : ∑ r ∈ B, max 0 (q - if r = r₀ then 1 - (8 * q - a + 1 / 1000) else a) =
        max 0 (9 * q - a + 1 / 1000 - 1) + 2 * (q - a) := by
      rw [← Finset.add_sum_erase B _ hr₀, ite_eq_left rfl,
        Finset.sum_congr rfl fun r hr => by rw [ite_eq_right (Finset.ne_of_mem_erase hr)],
        Finset.sum_const, Finset.card_erase_of_mem hr₀, hB3,
        max_eq_right (by linarith : (0 : ℝ) ≤ q - a),
        show q - (1 - (8 * q - a + 1 / 1000)) = 9 * q - a + 1 / 1000 - 1 by ring, nsmul_eq_mul]
      norm_num
    have hcount' := hcount.trans_eq hsum
    linarith
  -- The remaining orders below `31`.
  have hex : ¬((e = 8 ∨ e = 9 ∨ e = 19) ∧ B.card = (e + 4) / 8 + 1) := by
    rintro ⟨h | h | h, hc⟩
    · exact h89 ⟨Or.inl h, by rw [hc, h]⟩
    · exact h89 ⟨Or.inr h, by rw [hc, h]⟩
    · exact h193 ⟨h, by rw [hc, h]⟩
  have := double_fin he he31 he60060 hj hex hqa hwa hA hB (by linarith) hz1w hw hPq
  linarith

/-- **The short sample above `c/5`**. On `c/5 ≤ a ≤ 24/385`, excess at
`c = 67/220` on multiples of `60060` is impossible: with `q = t₃` the growth `Z(2q) ≥ 2 Z(q)` gives
`P(c) ≤ 7a/8 ≤ μ`. -/
theorem late_double {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h60060 : ∀ᶠ n in U, 60060 ∣ n) (ha : 67 / 1100 ≤ a)
    (ha' : a ≤ 24 / 385) : P (67 / 220) ≤ 3 / 55 := by
  by_contra! hH
  have hgrow := double_core (q := 67 / 220 - 3 * a) hP h60060 (by linarith) hH (by linarith)
    le_rfl (by linarith) (by linarith) (by linarith) (by linarith)
    (by
      intro p hp
      simp only [doubleSidesA, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num <;> linarith)
    (by
      intro p hp
      simp only [doubleSidesB, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num <;> linarith)
    (Or.inr ⟨by linarith, by
      rcases le_total 0 (9 * (67 / 220 - 3 * a) - a + 1 / 1000 - 1) with h | h
      · rw [max_eq_right h]
        linarith
      · rw [max_eq_left h]
        linarith⟩)
  have hpair := doubledPair U S P a hP h60060 (by linarith) hH
  have htel : P (67 / 220) = windowMass P a (67 / 220) + windowMass P a (67 / 220 - a) +
      windowMass P a (67 / 220 - 2 * a) + windowMass P a (67 / 220 - 3 * a) := by
    rw [windowTelescoping hP (67 / 220) 4 (by norm_num; linarith)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hz1 := hpair (67 / 220 - a) (67 / 220 - a) (by linarith) (by linarith) (by linarith)
  have hz02 := hpair (67 / 220) (67 / 220 - 2 * a) (by norm_num) (by linarith) (by linarith)
  have hz1w := hpair (67 / 220 - a) (2 * (67 / 220 - 3 * a)) (by linarith) (by linarith)
    (by linarith)
  linarith

/-- **The donor below `c/5`**. On `1099/20000 ≤ a ≤ c/5`, excess at
`c = 67/220` on multiples of `60060` leaves the prefix through `t₄ = c - 4a` above
`μ - 7a/8 - δ`, with `δ = max(0, (6c - 1 - 15a)/4)`, by double growth at `q = t₃ - δ`. -/
theorem double_low {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h60060 : ∀ᶠ n in U, 60060 ∣ n) (ha : 1099 / 20000 ≤ a)
    (ha' : a ≤ 67 / 1100) (hH : 3 / 55 < P (67 / 220)) :
    3 / 55 - 7 * a / 8 - max 0 ((6 * (67 / 220) - 1 - 15 * a) / 4) < P (67 / 220 - 4 * a) := by
  have ha0 : 0 < a := by linarith
  obtain ⟨-, hlip, -⟩ := windowMassBounds U S P _ a hP.toIsProfile
    (leastPositive_actualPeriod hP ha0)
  have hpair := doubledPair U S P a hP h60060 ha hH
  have hz1 := hpair (67 / 220 - a) (67 / 220 - a) (by linarith) (by linarith) (by linarith)
  have hz02 := hpair (67 / 220) (67 / 220 - 2 * a) (by norm_num) (by linarith) (by linarith)
  -- The prefix is four windows and the prefix through `t₄`.
  have htel : P (67 / 220) = windowMass P a (67 / 220) + windowMass P a (67 / 220 - a) +
      windowMass P a (67 / 220 - 2 * a) + windowMass P a (67 / 220 - 3 * a) +
        P (67 / 220 - 4 * a) := by
    simp only [windowMass]
    rw [show (67 : ℝ) / 220 - a - a = 67 / 220 - 2 * a by ring,
      show (67 : ℝ) / 220 - 2 * a - a = 67 / 220 - 3 * a by ring,
      show (67 : ℝ) / 220 - 3 * a - a = 67 / 220 - 4 * a by ring]
    ring
  -- The side tables hold on both pieces; `(19, 3)` is covered by `(1)`.
  have hsides (q : ℝ) (hq : q = 67 / 220 - 3 * a ∧ 91 / 1650 ≤ a ∨
      q = (1 + 3 * a - 2 * (67 / 220)) / 4 ∧ a ≤ 91 / 1650) :
      (∀ p ∈ doubleSidesA,
        (3 * a / 4 + (67 / 220 - 3 * a - q) - 3 / 55) * p.1 + p.2 * (q - a) ≤ 0) ∧
      ∀ p ∈ doubleSidesB,
        (a + (67 / 220 - 3 * a - q) - 3 / 55) * p.1 + a - p.2 * (2 * a - (q - a)) ≤ 0 := by
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · simp only [doubleSidesA, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hq with ⟨rfl, hq⟩ | ⟨rfl, hq⟩ <;>
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num <;> linarith
    · simp only [doubleSidesB, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hq with ⟨rfl, hq⟩ | ⟨rfl, hq⟩ <;>
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num <;> linarith
  rcases le_total (91 / 1650) a with h | h
  · -- `δ = 0` and `q = t₃`.
    obtain ⟨hA, hB⟩ := hsides _ (Or.inl ⟨rfl, h⟩)
    have hgrow := double_core (q := 67 / 220 - 3 * a) hP h60060 ha hH (by linarith) le_rfl
      (by linarith) (by linarith) (by linarith) (by linarith) hA hB (Or.inl (by linarith))
    have hz1w := hpair (67 / 220 - a) (2 * (67 / 220 - 3 * a)) (by linarith) (by linarith)
      (by linarith)
    rw [max_eq_left (by linarith)]
    linarith
  · -- `δ = (6c - 1 - 15a)/4` and `q = t₃ - δ`.
    obtain ⟨hA, hB⟩ := hsides _ (Or.inr ⟨rfl, h⟩)
    have hgrow := double_core (q := (1 + 3 * a - 2 * (67 / 220)) / 4) hP h60060 ha hH
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hA hB
      (Or.inl (by linarith))
    have hz1w := hpair (67 / 220 - a) (2 * ((1 + 3 * a - 2 * (67 / 220)) / 4)) (by linarith)
      (by linarith) (by linarith)
    have hz3 := hlip ((1 + 3 * a - 2 * (67 / 220)) / 4) (67 / 220 - 3 * a) (by linarith)
    rw [max_eq_right (by linarith)]
    linarith

end Erdos361.Row3
