module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.A1.Labels
import Erdos361.UpperBound.Anchors.A1.Sixfold
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row3.Doubled
import Erdos361.UpperBound.Rows.Row3.Doubling
import Erdos361.UpperBound.Rows.Row3.LateSix
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 3: the doubled growth comparison of the final interval

On `108/1705 ≤ a ≤ 327/5000`, excess `P(c) > μ` at `c = 67/220` on multiples of `60060` is
impossible. The prefix is `m = z₀ + z₁ + z₂ + z₃` with `zᵢ = Z(c - i a)`. The doubled pair
gives `z₁ ≤ a/4`, `z₀ + z₂ ≤ a/2` and `z₀ + Z(2q) ≤ a/2` for `q = min(t₃, (1 + a - 2c)/4)`,
and the sixfold test gives `z₂ ≤ a/6 + δ` for `δ = t₂ - min(t₂, (1 + a)/6)`. The doubled
dichotomy at `q` then closes every case but the order `8` with `B = {0}`:

* a diverging order gives `Z(2q) ≥ 2 Z(q)` and `m ≤ 5a/6 + D + δ/2`, with `D = t₃ - q`;
* an order `e ≥ 16` gives `m ≤ 3a/4 + D + (q - a)(1/12 + κ + 1/32)` for `δ ≤ 2κa` by
  comparing `|B|/e` with `1/12 + κ + 1/(2e)`;
* the orders `8` and `9` are checked label count by label count.

At order `8` with `B = {0}` the target has label `4`, label `0` is filled from `2q - a < 1/6`,
and the prefix through `c` lies in label `0` from `a` and in one label of each of `{1, 3}` and
`{5, 7}` from `5/24` (`eight_one`). -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row3

open Shared A1

/-- The nonzero multiples of `4` modulo `8`. -/
theorem eight_four : ∀ k : ZMod 8, 4 * k ≠ 0 → 4 * k = 4 := by
  decide +kernel

/-- Every nonzero label modulo `8` reaches `4` in at most four copies, and an even one in at
most two. -/
theorem eight_mul : ∀ ℓ : ZMod 8, ℓ ≠ 0 → ∃ m ∈ ({1, 2, 4} : Finset ℕ),
    (m : ZMod 8) * ℓ = 4 ∧ (ℓ ∈ ({2, 4, 6} : Finset (ZMod 8)) → m ≤ 2) := by
  decide +kernel

/-- The labels left by the complementary pairs. -/
theorem eight_labels : ∀ o₁ ∈ ({1, 3} : Finset (ZMod 8)), ∀ o₅ ∈ ({5, 7} : Finset (ZMod 8)),
    ∀ ℓ : ZMod 8, ℓ ∉ ({2, 4, 6, 4 - o₁, 4 - o₅} : Finset (ZMod 8)) →
      ℓ ∈ ({0, o₁, o₅} : Finset (ZMod 8)) := by
  decide +kernel

/-- The orders below `16` that do not divide `60060`. -/
theorem small_orders {e : ℕ} (he : ¬e ∣ 60060) (he0 : 0 < e) (he16 : e < 16) : e = 8 ∨ e = 9 := by
  interval_cases e <;> omega

/-- **Order eight with `B = {0}`**. Let the targets have nonzero
label modulo `8` and let label `0` be filled from `n/6`. Then the prefix through `c` lies in label
`0` above `a` and in one label of each pair `{1, 3}`, `{5, 7}` above `5/24`. -/
theorem eight_one {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h60060 : ∀ᶠ n in U, 60060 ∣ n)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 8) ≠ 0)
    (htail : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod 8) = 0 → (1 / 6 : ℝ) * n ≤ y → y ∈ S n)
    (hac : a ≤ 67 / 220) :
    P (67 / 220) * 8 ≤ (67 / 220 - a) + 2 * (67 / 220 - 5 / 24) := by
  classical
  have hb4 : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4 := by
    filter_upwards [hb, h60060] with n hn h6
    obtain ⟨k, rfl⟩ := (by norm_num : 4 ∣ 60060).trans h6
    push_cast at hn ⊢
    exact eight_four k hn
  have hfloor := floor_of_tail hP hb4 (F := {0}) (H₀ := 1 / 6)
    (htail.mono fun n hn y hy hyH => hn y (Finset.mem_singleton.mp hy) hyH) (by norm_num)
  -- Every member of nonzero label lies above `5n/24`, and above `5n/12` at an even label.
  have hlow : ∀ᶠ n : ℕ in U, ∀ z ∈ S n, (z : ZMod 8) ≠ 0 → (5 / 24 : ℝ) * n < z ∧
      ((z : ZMod 8) ∈ ({2, 4, 6} : Finset (ZMod 8)) → (5 / 12 : ℝ) * n < z) := by
    filter_upwards [hfloor] with n hn z hz hz0
    obtain ⟨m, hm, hmz, hm2⟩ := eight_mul z hz0
    have h := hn z hz 0 (S n).zero_mem m (by simp [hmz])
    have hm4 : (m : ℝ) ≤ 4 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> norm_num
    have hz0' : (0 : ℝ) ≤ z := Nat.cast_nonneg z
    push_cast at h
    refine ⟨by nlinarith, fun hev => ?_⟩
    have : (m : ℝ) ≤ 2 := by exact_mod_cast hm2 hev
    nlinarith
  -- Two members of complementary labels through `c n` would reach the target.
  have hpair (r s : ZMod 8) (hrs : 4 - 1 * r - s = 0) : ∀ᶠ n : ℕ in U,
      (∀ z ∈ S n, 1 ≤ z → z ≤ ⌊(67 / 220 : ℝ) * n⌋₊ → (z : ZMod 8) ≠ r) ∨
      (∀ z ∈ S n, 1 ≤ z → z ≤ ⌊(67 / 220 : ℝ) * n⌋₊ → (z : ZMod 8) ≠ s) := by
    filter_upwards [hfloor] with n hn
    by_contra! h
    obtain ⟨⟨z, hz, -, hzc, hzr⟩, ⟨z', hz', -, hz'c, hz's⟩⟩ := h
    have h1 := hn z hz z' hz' 1 (by rw [hzr, hz's, Nat.cast_one, hrs]; simp)
    have hc : (z : ℝ) ≤ 67 / 220 * n :=
      (Nat.cast_le.mpr hzc).trans (Nat.floor_le (by positivity))
    have hc' : (z' : ℝ) ≤ 67 / 220 * n :=
      (Nat.cast_le.mpr hz'c).trans (Nat.floor_le (by positivity))
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast at h1
    linarith
  obtain ⟨o₁, hoe₁, hA₁⟩ : ∃ o₁ ∈ ({1, 3} : Finset (ZMod 8)),
      ∀ᶠ n : ℕ in U, ∀ z ∈ S n, 1 ≤ z → z ≤ ⌊(67 / 220 : ℝ) * n⌋₊ → (z : ZMod 8) ≠ 4 - o₁ := by
    rcases Ultrafilter.eventually_or.mp (hpair 1 3 (by decide)) with h | h
    · exact ⟨3, by decide, by rwa [show (4 : ZMod 8) - 3 = 1 by decide]⟩
    · exact ⟨1, by decide, by rwa [show (4 : ZMod 8) - 1 = 3 by decide]⟩
  obtain ⟨o₅, hoe₅, hA₅⟩ : ∃ o₅ ∈ ({5, 7} : Finset (ZMod 8)),
      ∀ᶠ n : ℕ in U, ∀ z ∈ S n, 1 ≤ z → z ≤ ⌊(67 / 220 : ℝ) * n⌋₊ → (z : ZMod 8) ≠ 4 - o₅ := by
    rcases Ultrafilter.eventually_or.mp (hpair 5 7 (by decide)) with h | h
    · exact ⟨7, by decide, by rwa [show (4 : ZMod 8) - 7 = 5 by decide]⟩
    · exact ⟨5, by decide, by rwa [show (4 : ZMod 8) - 5 = 7 by decide]⟩
  have hE : Tendsto (fun n : ℕ => (⌊(67 / 220 : ℝ) * n⌋₊ : ℝ) / n) U (𝓝 (67 / 220)) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by norm_num)))
  have h := prefix_le_of_labels hP (fun n => ⌊(67 / 220 : ℝ) * n⌋₊) hE {0, o₁, o₅} ?_
    (fun r n => if r = 0 then (leastPositive (S n) : ℝ) else 5 / 24 * n)
    (fun r => if r = 0 then a else 5 / 24) (fun r => ?_) (fun r => ?_)
  · have hsum : ∑ r ∈ ({0, o₁, o₅} : Finset (ZMod 8)),
        max 0 (67 / 220 - (if r = 0 then a else 5 / 24)) =
        max 0 (67 / 220 - a) + 2 * max 0 (67 / 220 - 5 / 24) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hoe₁ hoe₅
      have ho₁ : o₁ ≠ 0 := by rcases hoe₁ with rfl | rfl <;> decide
      have ho₅ : o₅ ≠ 0 := by rcases hoe₅ with rfl | rfl <;> decide
      have ho₁₅ : o₁ ≠ o₅ := by
        rcases hoe₁ with rfl | rfl <;> rcases hoe₅ with rfl | rfl <;> decide
      rw [Finset.sum_insert (by simp [Ne.symm ho₁, Ne.symm ho₅]), Finset.sum_pair ho₁₅,
        ite_eq_left rfl, ite_eq_right ho₁, ite_eq_right ho₅]
      ring
    rw [hsum, max_eq_right (by linarith), max_eq_right (by norm_num)] at h
    exact h
  · filter_upwards [hlow, hA₁, hA₅] with n hn hn₁ hn₅ z hz h1 hzE
    have hzc : (z : ℝ) ≤ 67 / 220 * n :=
      (Nat.cast_le.mpr hzE).trans (Nat.floor_le (by positivity))
    refine eight_labels o₁ hoe₁ o₅ hoe₅ _ fun hmem => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hev | hev | hev | hev | hev
    rotate_left 3
    · exact hn₁ z hz h1 hzE hev
    · exact hn₅ z hz h1 hzE hev
    all_goals
      replace hev : (z : ZMod 8) ∈ ({2, 4, 6} : Finset (ZMod 8)) := by simp [hev]
      have hz0 : (z : ZMod 8) ≠ 0 := fun h0 => by
        rw [h0] at hev
        exact absurd hev (by decide)
      have := (hn z hz hz0).2 hev
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  · by_cases hr : r = 0
    · simpa only [ite_eq_left hr] using hP.scale
    · simp only [ite_eq_right hr]
      exact tendsto_div_of_abs_sub_le hP.le_atTop (K := 0)
        (Eventually.of_forall fun n => by simp)
  · by_cases hr : r = 0
    · refine Eventually.of_forall fun n z hz h1 _ => ?_
      rw [ite_eq_left hr]
      exact_mod_cast (Nat.sInf_le ⟨h1, hz⟩ : leastPositive (S n) ≤ z)
    · filter_upwards [hlow] with n hn z hz _ hzr
      rw [ite_eq_right hr]
      exact ((hn z hz (hzr ▸ hr)).1).le

/-- **The core of the growth comparison**. Let `t` and `q` be the
cuts of one piece of the interval, with `δ = t₂ - t ≤ 2κa`, and let the divergent bound, the
bound for orders `e ≥ 16` and the label counts at the orders `8` and `9` hold on the piece. Then
excess at `c` leaves only the order `8` with `B = {0}`: targets outside label `0` and that label
filled from each `H₀ > 2q - a`. -/
theorem late_core {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t q κ : ℝ}
    (hP : StandingProfile U S P a) (h60060 : ∀ᶠ n in U, 60060 ∣ n) (ha : 108 / 1705 ≤ a)
    (ha' : a ≤ 327 / 5000) (hH : 3 / 55 < P (67 / 220)) (ht : 2389 / 13750 ≤ t)
    (htc : t ≤ 67 / 220 - 2 * a) (ht6 : 6 * t ≤ 1 + a) (hqa : a ≤ q)
    (hq3 : q ≤ 67 / 220 - 3 * a) (hq2 : 2 * (67 / 220 + 2 * q) ≤ 1 + a)
    (hδ : 67 / 220 - 2 * a - t ≤ 2 * κ * a)
    (hdiv : 5 * a / 6 + (67 / 220 - 3 * a - q) + (67 / 220 - 2 * a - t) / 2 ≤ 3 / 55)
    (hlarge : 3 * a / 4 + (67 / 220 - 3 * a - q) + (q - a) * (1 / 12 + κ + 1 / 32) ≤ 3 / 55)
    (hfin : ∀ e j : ℕ, (e = 8 ∧ 2 ≤ j ∧ j ≤ 8 ∨ e = 9 ∧ 1 ≤ j ∧ j ≤ 9) → ∀ X Y w : ℝ,
      X ≤ a / 2 → X ≤ 2 * a / 3 + (67 / 220 - 2 * a - t) - w → Y * e ≤ j * (q - a) →
      ((2 * j - 1 : ℕ) : ℝ) * a ≤ e * w → X + a / 4 + Y + (67 / 220 - 3 * a - q) ≤ 3 / 55) :
    (∀ᶠ n : ℕ in U, (n : ZMod 8) ≠ 0) ∧ ∀ H₀, 2 * q - a < H₀ →
      ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod 8) = 0 → H₀ * n ≤ y → y ∈ S n := by
  have ha0 : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP ha0
  obtain ⟨-, hlip, -⟩ := windowMassBounds U S P _ a hP.toIsProfile hx
  have hpair := doubledPair U S P a hP h60060 (by linarith) hH
  -- The prefix is the four windows.
  have htel : P (67 / 220) = windowMass P a (67 / 220) + windowMass P a (67 / 220 - a) +
      windowMass P a (67 / 220 - 2 * a) + windowMass P a (67 / 220 - 3 * a) := by
    rw [windowTelescoping hP (67 / 220) 4 (by norm_num; linarith)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hz1 := hpair (67 / 220 - a) (67 / 220 - a) (by linarith) (by linarith) (by linarith)
  have hz02 := hpair (67 / 220) (67 / 220 - 2 * a) (by norm_num) (by linarith) (by linarith)
  have hz0w := hpair (67 / 220) (2 * q) (by norm_num) (by linarith) hq2
  have hsix := late_sixfold hP h60060 ha ha' hH ht htc ht6
  have hz2 := hlip t (67 / 220 - 2 * a) htc
  have hz3 := hlip q (67 / 220 - 3 * a) hq3
  rcases doubled_dichotomy (q := q) hP ha0 h60060 (by linarith) (by linarith) with hgrow |
    ⟨e, B, he, he60060, h0B, hw, hprefix, hmiss, htail, -, -⟩
  · -- A diverging order.
    exfalso
    linarith
  -- A fixed order: the prefix through `t₃` is the prefix through `q` and a strip of width `D`.
  have hP3 : windowMass P a (67 / 220 - 3 * a) ≤ P q + (67 / 220 - 3 * a - q) := by
    have h0 := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (67 / 220 - 3 * a - a)
      (by linarith)
    have := profile_sub_le hP.toIsProfile hq3
    unfold windowMass
    linarith
  have hPq := hprefix q hqa le_rfl
  have hj : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, h0B⟩
  have hepos : (0 : ℝ) < e := by exact_mod_cast he
  rcases le_or_gt 16 e with he16 | he16
  · -- Orders `e ≥ 16`: compare `ρ = |B|/e` with the switch point.
    exfalso
    have he16' : (16 : ℝ) ≤ e := by exact_mod_cast he16
    set ρ := (B.card : ℝ) / e with hρ
    set η := (1 : ℝ) / e with hη
    have hη0 : 0 < η := by positivity
    have hη16 : η ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) he16'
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
    have h2 : η * (q - a) ≤ 1 / 16 * (q - a) := mul_le_mul_of_nonneg_right hη16 hqa'
    rcases le_or_gt (2 * ρ - η) (1 / 6 + 2 * κ) with hcase | hcase
    · have h1 : ρ * (q - a) ≤ (1 / 6 + 2 * κ + η) / 2 * (q - a) :=
        mul_le_mul_of_nonneg_right (by linarith) hqa'
      linarith
    · have h1 : ρ * (q - 3 * a) ≤ (1 / 6 + 2 * κ + η) / 2 * (q - 3 * a) :=
        mul_le_mul_of_nonpos_right (by linarith) (by linarith)
      linarith
  · -- Orders `8` and `9`.
    have hBe : B.card ≤ e := by
      have : NeZero e := ⟨he.ne'⟩
      simpa [ZMod.card] using Finset.card_le_univ B
    have he89 := small_orders he60060 he he16
    by_cases h81 : e = 8 ∧ B.card = 1
    · -- Order `8` with `B = {0}`.
      obtain ⟨rfl, hB1⟩ := h81
      obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hB1
      obtain rfl : r = 0 := (Finset.mem_singleton.mp h0B).symm
      refine ⟨hmiss.mono fun n hn h0 => hn (by rw [h0]; decide), fun H₀ hH₀ => ?_⟩
      filter_upwards [htail H₀ hH₀] with n hn y hy hyH
      exact hn y (by rw [hy]; decide) hyH
    · exfalso
      have := hfin e B.card (by omega) _ _ _ hz02 (by linarith) hPq hw
      linarith

/-- **The final interval**. On `108/1705 ≤ a ≤ 327/5000`, excess at
`c = 67/220` on multiples of `60060` is impossible. -/
theorem late_final {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h60060 : ∀ᶠ n in U, 60060 ∣ n) (ha : 108 / 1705 ≤ a)
    (ha' : a ≤ 327 / 5000) : P (67 / 220) ≤ 3 / 55 := by
  by_contra! hH
  obtain ⟨q, hq, hphys⟩ : ∃ q : ℝ, 2 * q - a < 1 / 6 ∧ (∀ᶠ n : ℕ in U, (n : ZMod 8) ≠ 0) ∧
      ∀ H₀, 2 * q - a < H₀ →
        ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod 8) = 0 → H₀ * n ≤ y → y ∈ S n := by
    rcases le_total a (7 / 110) with h | h
    · refine ⟨(1 + a - 2 * (67 / 220)) / 4, by linarith, late_core hP h60060 ha ha' hH
        (t := (1 + a) / 6) (q := (1 + a - 2 * (67 / 220)) / 4) (κ := 13 / 2592) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) ?_⟩
      rintro e j (⟨rfl, hj⟩ | ⟨rfl, hj⟩) X Y w h1 h2 h3 h4 <;> obtain ⟨hj1, hj2⟩ := hj <;>
        interval_cases j <;> norm_num at h3 h4 ⊢ <;> linarith
    · refine ⟨67 / 220 - 3 * a, by linarith, late_core hP h60060 ha ha' hH
        (t := 67 / 220 - 2 * a) (q := 67 / 220 - 3 * a) (κ := 0) (by linarith) le_rfl (by linarith)
        (by linarith) le_rfl (by linarith) (by linarith) (by linarith) (by linarith) ?_⟩
      rintro e j (⟨rfl, hj⟩ | ⟨rfl, hj⟩) X Y w h1 h2 h3 h4 <;> obtain ⟨hj1, hj2⟩ := hj <;>
        interval_cases j <;> norm_num at h3 h4 ⊢ <;> linarith
  have h := eight_one hP h60060 hphys.1
    ((hphys.2 (1 / 6) hq).mono fun n hn y hy hyH => hn y hy hyH) (by linarith)
  linarith

end Erdos361.Row3
