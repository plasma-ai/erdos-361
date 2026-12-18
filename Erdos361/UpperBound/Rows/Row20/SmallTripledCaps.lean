module

public import Erdos361.UpperBound.Rows.Row20.SmallTripledPhysical
public import Erdos361.UpperBound.Rows.Row20.SmallTripledWidths
public import Erdos361.UpperBound.Rows.Row20.ShortTripledSearch
public import Erdos361.UpperBound.Anchors.A15.TripledWidths
public import Erdos361.Certificates.T6TripledWidths.CoreCoverage
public import Erdos361.Certificates.T6TripledWidths.TripleSearch

import Erdos361.UpperBound.Rows.Row20.SmallTripledFinite
import Erdos361.UpperBound.Rows.Row20.SmallTripledEleven
import Erdos361.Certificates.T6TripledWidths.SearchSmall
import Erdos361.Certificates.T6TripledWidths.SearchPrime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The tripled comparisons at the two small minimum scales

At orders 13, 17, 23, 26 and 29 a unit carries the core to a key of the width tables of its
scale range. Order 11 uses the geometric comparisons at the join and at the cutoff. Orders 8
and 18 are proved separately.
-/

@[expose] public section

open Filter
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row20

open A15 Shared TripledPrime Erdos361.Certificates.T6TripledWidths Erdos361.Certificates.T6SmallTripled

/-- A Boolean check that tables list every known key of the given orders. -/
theorem keys_of_all {T : WidthTables} {orders : List ℕ}
    (h : knownKeys.all (fun key => !(orders.contains key.order) || T.keys.contains key) = true)
    {e : ℕ} (he : e ∈ orders) : ∀ key ∈ knownKeys, key.order = e → key ∈ T.keys := by
  intro key hk ho
  by_contra hn
  have h' := List.all_eq_true.mp h key hk
  have h₁ : orders.contains key.order = true := List.contains_iff_mem.mpr (ho ▸ he)
  have h₂ : T.keys.contains key = false := Bool.eq_false_iff.mpr fun hc => hn (List.contains_iff_mem.mp hc)
  rw [h₁, h₂] at h'
  simp at h'

/-- A core with full tails at the heights `k*(1+c)/3` contradicts excess at the join when a
unit carries it to a key of checked tables at a scale floor below the minimum scale. -/
theorem table_core_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a c : ℝ} {e k : ℕ} [NeZero e] {F : ℚ} {T : WidthTables} {H : ℕ → ℚ}
    (hP : StandingProfile U S P a) (hF : (F : ℝ) ≤ a) (hF₀ : 0 ≤ F) (haU : a ≤ highStart)
    (hT : T.OK) (hkeys : ∀ key ∈ knownKeys, key.order = e → key ∈ T.keys)
    (checks : WidthChecksOn F T e H) (hH : ∀ j : ℕ, (H j : ℝ) = j * ((1 + c) / 3))
    (hc₀ : 0 ≤ c) (hc : c < 1 / 30) (hk : (e + 1) / 3 = k + 1) {reps : List ℕ}
    (hcovered : targetsCovered 420 e reps = true)
    (hsearch : ∀ t ∈ reps, t < e ∧ coreSearch e t k = true)
    (hclass : ∀ᶠ n : ℕ in U, 420 ∣ n) (hexA : benchmark < P anchor)
    {C : Finset (ZMod e)} {b : ZMod e} (hcard : C.card = (e + 1) / 3) (hzero : 0 ∈ C)
    (hmiss : b ∉ C + C + C) (haper : Aperiodic (C + C + C))
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ e ∣ leastPositive (S n))
    (htails : ∀ j : ℕ, 0 < j → ∀ r ∈ sumFinset (fun _ : Fin j => C),
      ProfileTail U S (1 : ZMod e) r (j * ((1 + c) / 3))) : False := by
  have h₁ : (H 1 : ℝ) = (1 + c) / 3 := by rw [hH]; norm_num
  have h₂ : (H 2 : ℝ) = 2 * ((1 + c) / 3) := by rw [hH]; norm_num
  refine hexA.not_ge (profile_le_of_covered_table_core hP hF hF₀ haU hT hkeys checks
    (fun j _ => by rw [hH]; exact mul_nonneg (Nat.cast_nonneg j) (by linarith)) ?_ ?_ ?_ hcovered hsearch
    (hcard.trans hk) hzero hmiss haper hclass (hb.mono fun _ h => h.1)
    fun j hj r hr => by rw [hH]; exact htails j hj r hr)
  · rw [h₁]; norm_num [anchor]; linarith
  · rw [h₁]; norm_num [anchor]; linarith
  · rw [h₂]; norm_num [anchor]; linarith

/-- The tiny heights are the heights `k*(1+1/135)/3`. -/
theorem tinyHeight_cast (j : ℕ) : (tinyHeight j : ℝ) = j * ((1 + 1 / 135) / 3) := by
  simp only [tinyHeight]
  push_cast
  ring

/-- The small heights are the heights `k*(1+shortStart)/3`. -/
theorem smallHeight_cast (j : ℕ) : (smallHeight j : ℝ) = j * ((1 + shortStart) / 3) := by
  simp only [smallHeight, scaleFloor, shortStart]
  push_cast
  ring

/-- At an order whose cores a unit carries to keys of checked tables, a rate holds for the
actual saturated quotients at minimum scales between the table floor and `c`. -/
theorem table_finite {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a c θ : ℝ}
    {e k : ℕ} [NeZero e] {F : ℚ} {T : WidthTables} {H : ℕ → ℚ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) (hF : (F : ℝ) ≤ a) (hF₀ : 0 ≤ F)
    (ha : a ≤ c) (hT : T.OK) (hkeys : ∀ key ∈ knownKeys, key.order = e → key ∈ T.keys)
    (checks : WidthChecksOn F T e H) (hH : ∀ j : ℕ, (H j : ℝ) = j * ((1 + c) / 3))
    (hc₀ : 0 ≤ c) (hc : c < 1 / 30) (hk : (e + 1) / 3 = k + 1) {reps : List ℕ}
    (hcovered : targetsCovered 420 e reps = true)
    (hsearch : ∀ t ∈ reps, t < e ∧ coreSearch e t k = true) (hexA : benchmark < P anchor)
    (hrank : (((e + 1) / 3 : ℕ) : ℝ) ≤ θ * e) :
    ∀ᶠ n : ℕ in U, ∀ T V : ℕ, 3 * (T + V) + 1 ≤ n + leastPositive (S n) →
      ActualTripledQuotient (S n) n (leastPositive (S n)) e T V →
      let X := (rowResidues (S n) (leastPositive (S n)) T).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e)
      let Y := (rowResidues (S n) (leastPositive (S n)) V).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e)
      (X + Y).card = (e + 1) / 3 → X.card + Y.card = (X + Y).card + 1 →
      ((rowResidues (S n) (leastPositive (S n)) T).card : ℝ) +
        (rowResidues (S n) (leastPositive (S n)) V).card ≤ θ * leastPositive (S n) :=
  finiteSmallTripled_of_core (NeZero.pos e) hP hclass ha hrank fun hcard hzero hmiss haper hb htails =>
    table_core_false hP hF hF₀ ((ha.trans hc.le).trans (by norm_num [highStart])) hT hkeys checks hH hc₀ hc hk
      hcovered hsearch (hclass.mono fun _ h => h.1) hexA hcard hzero hmiss haper hb htails

/-- On the tiny minimum scales the rate `13/34` holds for the actual saturated quotients at
every cutoff of the ramp, including at zero limiting scale. -/
theorem smallTripledCapsAt_tiny {s : ℝ} (hl : left ≤ s) (hr : s ≤ right) :
    SmallTripledCapsAt .tiny s 0 (1 / 135) := by
  intro U S P a hP hclass hex hexA hlo hhi η hη
  have hmin := hclass.mono fun _ h => h.2
  have hF : ((0 : ℚ) : ℝ) ≤ a := by simpa using hlo
  have h11 := finiteSmallTripled_of_core (e := 11) (θ := SmallTripledRate.tiny.value) (by norm_num) hP hclass
    hhi (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
    fun hcard hzero hmiss _ hb htails => smallEleven_core_false hP hl hr (hhi.trans_lt (by norm_num))
      (by norm_num) hmin hex hexA hcard hzero hmiss hb htails
  have h13 := table_finite (e := 13) (k := 3) (θ := SmallTripledRate.tiny.value) hP hclass hF le_rfl hhi
    tinyTables_ok (keys_of_all tiny_keys (by decide)) tiny_checks13 tinyHeight_cast (by norm_num) (by norm_num) rfl
    (reps := [1]) (by decide +kernel) (by simpa using coreSearch13_1) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  have h17 := table_finite (e := 17) (k := 5) (θ := SmallTripledRate.tiny.value) hP hclass hF le_rfl hhi
    tinyTables_ok (keys_of_all tiny_keys (by decide)) tiny_checks17 tinyHeight_cast (by norm_num) (by norm_num) rfl
    (reps := [1]) (by decide +kernel) (by simpa using coreSearch17_1) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  have h23 := table_finite (e := 23) (k := 7) (θ := SmallTripledRate.tiny.value) hP hclass hF le_rfl hhi
    tinyTables_ok (keys_of_all tiny_keys (by decide)) tiny_checks23 tinyHeight_cast (by norm_num) (by norm_num) rfl
    (reps := [1]) (by decide +kernel) (by simpa using coreSearch23_1) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  have h26 := table_finite (e := 26) (k := 8) (θ := SmallTripledRate.tiny.value) hP hclass hF le_rfl hhi
    tinyTables_ok (keys_of_all tiny_keys (by decide)) tiny_checks26 tinyHeight_cast (by norm_num) (by norm_num) rfl
    (reps := [2]) (by decide +kernel) (by simpa using coreSearch26_2) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  filter_upwards [h11, h13, h17, h23, h26] with n h11 h13 h17 h23 h26
  intro t u _ _ hbud e he h8 h18 hQ X Y hcard hslots
  have hle : ((rowResidues (S n) (leastPositive (S n)) t).card : ℝ) +
      (rowResidues (S n) (leastPositive (S n)) u).card ≤ SmallTripledRate.tiny.value * leastPositive (S n) := by
    simp only [SmallTripledRate.orders, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h8 rfl).elim
    · exact h11 t u hbud hQ hcard hslots
    · exact h13 t u hbud hQ hcard hslots
    · exact h17 t u hbud hQ hcard hslots
    · exact (h18 rfl).elim
    · exact h23 t u hbud hQ hcard hslots
    · exact h26 t u hbud hQ hcard hslots
  exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

/-- On the small minimum scales the rate `3/8` holds for the actual saturated quotients at
every cutoff of the ramp. -/
theorem smallTripledCapsAt_small {s : ℝ} (hl : left ≤ s) (hr : s ≤ right) :
    SmallTripledCapsAt .small s (1 / 135) shortStart := by
  intro U S P a hP hclass hex hexA hlo hhi η hη
  have hmin := hclass.mono fun _ h => h.2
  have hF : ((1 / 135 : ℚ) : ℝ) ≤ a := by push_cast; exact hlo
  have hc : shortStart < 1 / 30 := by norm_num [shortStart]
  have h11 := finiteSmallTripled_of_core (e := 11) (θ := SmallTripledRate.small.value) (by norm_num) hP hclass
    hhi (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
    fun hcard hzero hmiss _ hb htails => smallEleven_core_false hP hl hr (hhi.trans_lt hc)
      (by norm_num [shortStart]) hmin hex hexA hcard hzero hmiss hb htails
  have h13 := table_finite (e := 13) (k := 3) (θ := SmallTripledRate.small.value) hP hclass hF (by norm_num) hhi
    smallTables_ok (keys_of_all small_keys (by decide)) small_checks13 smallHeight_cast (by norm_num [shortStart]) hc rfl
    (reps := [1]) (by decide +kernel) (by simpa using coreSearch13_1) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  have h17 := table_finite (e := 17) (k := 5) (θ := SmallTripledRate.small.value) hP hclass hF (by norm_num) hhi
    smallTables_ok (keys_of_all small_keys (by decide)) small_checks17 smallHeight_cast (by norm_num [shortStart]) hc rfl
    (reps := [1]) (by decide +kernel) (by simpa using coreSearch17_1) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  have h23 := table_finite (e := 23) (k := 7) (θ := SmallTripledRate.small.value) hP hclass hF (by norm_num) hhi
    smallTables_ok (keys_of_all small_keys (by decide)) small_checks23 smallHeight_cast (by norm_num [shortStart]) hc rfl
    (reps := [1]) (by decide +kernel) (by simpa using coreSearch23_1) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  have h26 := table_finite (e := 26) (k := 8) (θ := SmallTripledRate.small.value) hP hclass hF (by norm_num) hhi
    smallTables_ok (keys_of_all small_keys (by decide)) small_checks26 smallHeight_cast (by norm_num [shortStart]) hc rfl
    (reps := [2]) (by decide +kernel) (by simpa using coreSearch26_2) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  have h29 := table_finite (e := 29) (k := 9) (θ := SmallTripledRate.small.value) hP hclass hF (by norm_num) hhi
    smallTables_ok (keys_of_all small_keys (by decide)) small_checks29 smallHeight_cast (by norm_num [shortStart]) hc rfl
    (reps := [1]) (by decide +kernel) (by simpa using coreSearch29_1) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  filter_upwards [h11, h13, h17, h23, h26, h29] with n h11 h13 h17 h23 h26 h29
  intro t u _ _ hbud e he h8 h18 hQ X Y hcard hslots
  have hle : ((rowResidues (S n) (leastPositive (S n)) t).card : ℝ) +
      (rowResidues (S n) (leastPositive (S n)) u).card ≤ SmallTripledRate.small.value * leastPositive (S n) := by
    simp only [SmallTripledRate.orders, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h8 rfl).elim
    · exact h11 t u hbud hQ hcard hslots
    · exact h13 t u hbud hQ hcard hslots
    · exact h17 t u hbud hQ hcard hslots
    · exact (h18 rfl).elim
    · exact h23 t u hbud hQ hcard hslots
    · exact h26 t u hbud hQ hcard hslots
    · exact h29 t u hbud hQ hcard hslots
  exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

end Erdos361.Row20
