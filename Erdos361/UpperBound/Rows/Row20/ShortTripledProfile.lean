module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledEleven
public import Erdos361.UpperBound.Rows.Row20.Joint.Rows

import Erdos361.UpperBound.Anchors.A15.TripledTailLimits
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.T6.PrimePowerTriples
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The actual short tripled pair and its remaining quotient orders -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row20

open Shared A15

/-- The orders other than eight and eleven allowed by the strict all-420
rank threshold, after the order-nine and order-twenty-seven exclusions. -/
def rampTripledDeepOrders : Finset ℕ := {13, 16, 17, 18, 19, 23, 24, 26, 29, 32, 38, 41}

/-- The exact rank conditions available for the core and its two inputs. -/
def RampTripledRanks (e r k : ℕ) : Prop :=
  e = 8 ∨ (e = 11 ∧ r = 4 ∧ k = 5) ∨
    (e ∈ rampTripledDeepOrders ∧ r = (e + 1) / 3 ∧ k = r + 1)

private theorem check_ramp_order : ∀ e : Fin 44, 0 < e.val → ¬ e.val ∣ 420 →
    4 * e.val < 11 * ((e.val + 1) / 3 + 1) →
    e.val = 8 ∨ e.val = 9 ∨ e.val = 11 ∨ e.val = 27 ∨ e.val ∈ rampTripledDeepOrders := by
  decide +kernel

private theorem finite_rampTripled_quotient {S : AddSubmonoid ℕ} {n x T V : ℕ}
    (hn : n ∉ S) (hx : x ∈ S) (hx₀ : 0 < x) (hclass : 420 ∣ n)
    (hbudget : 3 * (T + V) + 1 ≤ n + x)
    (hviol : (4 / 11 : ℝ) * x < (rowResidues S x T).card + (rowResidues S x V).card) :
    ∃ e, e < 44 ∧ ¬ e ∣ 420 ∧ ActualTripledQuotient S n x e T V ∧
      let X := (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)
      let Y := (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod e)
      RampTripledRanks e (X + Y).card (X.card + Y.card) ∧ 4 * e < 11 * (X.card + Y.card) := by
  obtain ⟨e, hQ⟩ := exists_actualTripledQuotient hn hx hx₀ hbudget
  have hrecord := hQ
  obtain ⟨he₀, he, hmiss, haper, -⟩ := hQ
  have : NeZero x := ⟨hx₀.ne'⟩
  have : NeZero e := ⟨he₀.ne'⟩
  let π := (ZMod.castHom he (ZMod e)).toAddMonoidHom
  let X := (rowResidues S x T).image π
  let Y := (rowResidues S x V).image π
  have hX : (0 : ZMod e) ∈ X := Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, map_zero _⟩
  have hY : (0 : ZMod e) ∈ Y := Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, map_zero _⟩
  have hC : (0 : ZMod e) ∈ X + Y := Finset.mem_add.mpr ⟨0, hX, 0, hY, zero_add _⟩
  change (n : ZMod e) ∉ tripled X Y at hmiss
  change Aperiodic (tripled X Y) at haper
  have he420 : ¬ e ∣ 420 := by
    intro hd
    rw [(ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hclass)] at hmiss
    have h₂ : (0 : ZMod e) ∈ (X + Y) + (X + Y) := Finset.mem_add.mpr ⟨0, hC, 0, hC, zero_add _⟩
    exact hmiss (Finset.mem_add.mpr ⟨0, h₂, 0, hC, zero_add _⟩)
  have hXc := card_mul_card_le_card_image_mul π (ZMod.castHom_surjective he) (rowResidues S x T)
  have hYc := card_mul_card_le_card_image_mul π (ZMod.castHom_surjective he) (rowResidues S x V)
  simp only [ZMod.card] at hXc hYc
  have hcx : (e : ℝ) * (rowResidues S x T).card ≤ (X.card : ℝ) * x := by
    rw [mul_comm (e : ℝ)]
    exact_mod_cast hXc
  have hcy : (e : ℝ) * (rowResidues S x V).card ≤ (Y.card : ℝ) * x := by
    rw [mul_comm (e : ℝ)]
    exact_mod_cast hYc
  have hlarge : 4 * e < 11 * (X.card + Y.card) := by
    have h := mul_lt_mul_of_pos_left hviol (show (0 : ℝ) < e by exact_mod_cast he₀)
    have h' : (4 * (e : ℝ)) * x < (11 * ((X.card : ℝ) + Y.card)) * x := by
      linarith only [h, hcx, hcy]
    exact_mod_cast (lt_of_mul_lt_mul_right h' (Nat.cast_nonneg x))
  obtain ⟨hr, hk⟩ := tripled_rank_bounds ⟨0, hX⟩ ⟨0, hY⟩ haper hmiss
  have hel : e < 44 := by omega
  refine ⟨e, hel, he420, hrecord, ?_, hlarge⟩
  change RampTripledRanks e (X + Y).card (X.card + Y.card)
  rcases shortTripled_rank_split he₀ he420 hr hk hlarge with h8 | h11 | ⟨he4620, -, hcore, hslots⟩
  · exact Or.inl h8
  · exact Or.inr (Or.inl h11)
  · have hn₃ := (by decide : 3 ∣ 420).trans hclass
    have h9 : e ≠ 9 := by
      intro h
      subst e
      exact hmiss (no_order9_core (X + Y) hn₃ (by omega))
    have h27 : e ≠ 27 := by
      intro h
      subst e
      exact hmiss (no_order27_core (X + Y) hn₃ (by omega))
    have h11 : e ≠ 11 := by
      intro h
      subst e
      exact he4620 (by decide)
    have hcap : 4 * e < 11 * ((e + 1) / 3 + 1) := by omega
    have he' : e = 8 ∨ e = 9 ∨ e = 11 ∨ e = 27 ∨ e ∈ rampTripledDeepOrders :=
      check_ramp_order ⟨e, hel⟩ he₀ he420 hcap
    rcases he' with h8 | h9' | h11' | h27' | hdeep
    · exact Or.inl h8
    · exact (h9 h9').elim
    · exact (h11 h11').elim
    · exact (h27 h27').elim
    · exact Or.inr (Or.inr ⟨hdeep, hcore, hslots⟩)

/-- A strict profile excess realized by one eventually constant quotient and two
inward-trimmed finite samples. All cutoffs, masses and labels refer to the same pair. -/
structure ActualShortTripledPair (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a t u : ℝ) (e : ℕ) where
  smaller : ℕ → ℕ
  larger : ℕ → ℕ
  target : ZMod e
  leftLabels : Finset (ZMod e)
  rightLabels : Finset (ZMod e)
  order_pos : 0 < e
  order_lt : e < 44
  order_not_dvd : ¬ e ∣ 420
  left_zero : 0 ∈ leftLabels
  right_zero : 0 ∈ rightLabels
  omits : target ∉ tripled leftLabels rightLabels
  aperiodic : Aperiodic (tripled leftLabels rightLabels)
  ranks : RampTripledRanks e (leftLabels + rightLabels).card (leftLabels.card + rightLabels.card)
  slot_excess : 4 * e < 11 * (leftLabels.card + rightLabels.card)
  smaller_limit : Tendsto (fun n => (smaller n : ℝ) / n) U (𝓝 t)
  larger_limit : Tendsto (fun n => (larger n : ℝ) / n) U (𝓝 u)
  left_mass : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (smaller n)).card : ℝ) / n)
    U (𝓝 (windowMass P a t))
  right_mass : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (larger n)).card : ℝ) / n)
    U (𝓝 (windowMass P a u))
  labels : ∀ᶠ n : ℕ in U, e ∣ leastPositive (S n) ∧ (n : ZMod e) = target ∧
    (rowResidues (S n) (leastPositive (S n)) (smaller n)).image
      (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = leftLabels ∧
    (rowResidues (S n) (leastPositive (S n)) (larger n)).image
      (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = rightLabels
  quotient : ∀ᶠ n : ℕ in U, ActualTripledQuotient (S n) n (leastPositive (S n)) e (smaller n) (larger n)
  budget : ∀ᶠ n : ℕ in U, smaller n ≤ larger n ∧ 3 * (smaller n + larger n) + 1 ≤ n + leastPositive (S n)
  excess : (4 / 11 : ℝ) * a < windowMass P a t + windowMass P a u
  finite_excess : ∀ᶠ n : ℕ in U, (4 / 11 : ℝ) * leastPositive (S n) <
    ((rowResidues (S n) (leastPositive (S n)) (smaller n)).card : ℝ) +
      (rowResidues (S n) (leastPositive (S n)) (larger n)).card

/-- Any strict excess in the all-420 ramp produces a fixed actual pair. -/
theorem exists_actualShortTripledPair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a)
    (hclass : ∀ᶠ n : ℕ in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ht : 0 ≤ t) (htu : t ≤ u) (hbudget : 3 * (t + u) ≤ 1 + a)
    (hviol : (4 / 11 : ℝ) * a < windowMass P a t + windowMass P a u) :
    ∃ e, Nonempty (ActualShortTripledPair U S P a t u e) := by
  let x := fun n => leastPositive (S n)
  have hx : IsActualPeriod U S x a := Row2.minimumPeriod hP (hclass.mono fun _ h => h.2) ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  let samples : Fin 6 → ℝ := ![t, u, t, u, t, u]
  have hnonneg (i : Fin 6) : 0 ≤ samples i := by
    fin_cases i <;> first | exact ht | exact ht.trans htu
  have hsum : (∑ i, samples i) ≤ 1 + a := by simp [samples, Fin.sum_univ_six]; linarith
  obtain ⟨W, -, hlim, hb, horder, hmass⟩ := inwardTrim U S P x a (fun n => n) 1 6 samples
    hP.toIsProfile hx hone (by linarith) hnonneg hsum
  have hW (n : ℕ) (i j : Fin 6) (hij : samples i = samples j) : W i n = W j n :=
    le_antisymm (horder i j hij.le n) (horder j i hij.ge n)
  have hbud : ∀ᶠ n in U, W 0 n ≤ W 1 n ∧ 3 * (W 0 n + W 1 n) + 1 ≤ n + x n := by
    filter_upwards [hb] with n hn
    refine ⟨horder 0 1 htu n, ?_⟩
    rw [Fin.sum_univ_six, hW n 2 0 rfl, hW n 3 1 rfl, hW n 4 0 rfl, hW n 5 1 rfl] at hn
    omega
  have hmass' := ((hmass 0).add (hmass 1)).sub (hx.tendsto.const_mul (4 / 11 : ℝ))
  have hbig := hmass'.eventually (lt_mem_nhds (sub_pos.mpr hviol))
  have hfinite : ∀ᶠ n in U, (4 / 11 : ℝ) * (x n : ℝ) <
      ((rowResidues (S n) (x n) (W 0 n)).card : ℝ) + (rowResidues (S n) (x n) (W 1 n)).card := by
    filter_upwards [hbig, hP.le_atTop (eventually_gt_atTop 0)] with n hgt hn₀
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hgt' := sub_pos.mp hgt
    rwa [← mul_div_assoc, ← add_div, div_lt_div_iff_of_pos_right hn'] at hgt'
  let good (n e : ℕ) := e < 44 ∧ ¬ e ∣ 420 ∧ ActualTripledQuotient (S n) n (x n) e (W 0 n) (W 1 n) ∧
    let X := (rowResidues (S n) (x n) (W 0 n)).image (ZMod.cast : ZMod (x n) → ZMod e)
    let Y := (rowResidues (S n) (x n) (W 1 n)).image (ZMod.cast : ZMod (x n) → ZMod e)
    RampTripledRanks e (X + Y).card (X.card + Y.card) ∧ 4 * e < 11 * (X.card + Y.card)
  have hev : ∀ᶠ n in U, ∃ e, good n e := by
    filter_upwards [hclass, hP.omits, hx.mem, hbud, hfinite] with n hn hom hxn hbu hv
    exact finite_rampTripled_quotient hom hxn hn.2 hn.1 hbu.2 hv
  classical
  let eₙ (n : ℕ) : ℕ := if h : ∃ e, good n e then h.choose else 0
  have hgood : ∀ᶠ n in U, good n (eₙ n) := by
    filter_upwards [hev] with n hn
    rw [show eₙ n = hn.choose from dite_eq_left hn]
    exact hn.choose_spec
  have hstop : ∀ᶠ n in U, eₙ n ≤ 43 := hgood.mono fun _ h => Nat.le_of_lt_succ h.1
  obtain ⟨e, -, hconst⟩ := boundedEventuallyConst U eₙ 43 hstop
  have hgood' : ∀ᶠ n in U, good n e := by
    filter_upwards [hconst, hgood] with n hc hg
    simpa only [hc] using hg
  have hQ : ∀ᶠ n : ℕ in U, ActualTripledQuotient (S n) n (x n) e (W 0 n) (W 1 n) :=
    hgood'.mono fun _ hn => hn.2.2.1
  obtain ⟨b, X, Y, hX, hY, hmiss, haper, hlabels⟩ := exists_fixed_tripled_labels hQ
  obtain ⟨n, hn, -, -, hXn, hYn⟩ := (hgood'.and hlabels).exists
  let Xn := (rowResidues (S n) (x n) (W 0 n)).image (ZMod.cast : ZMod (x n) → ZMod e)
  let Yn := (rowResidues (S n) (x n) (W 1 n)).image (ZMod.cast : ZMod (x n) → ZMod e)
  have hXn' : Xn = X := hXn
  have hYn' : Yn = Y := hYn
  have hranks := hn.2.2.2
  change RampTripledRanks e (Xn + Yn).card (Xn.card + Yn.card) ∧ 4 * e < 11 * (Xn.card + Yn.card) at hranks
  rw [hXn', hYn'] at hranks
  exact ⟨e, ⟨W 0, W 1, b, X, Y, hn.2.2.1.1, hn.1, hn.2.1, hX, hY, hmiss, haper, hranks.1, hranks.2,
    hlim 0, hlim 1, hmass 0, hmass 1, hlabels, hQ, hbud, hviol, hfinite⟩⟩

/-- The finite data for the order-eight comparison. The larger sample has a
limit, even when the minimum scale and both projected masses tend to zero.
The excess is at the Row 2 rate `179/500`, below the ramp rate `4/11`. -/
structure ActualOrderEightPair (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (u : ℝ) where
  smaller : ℕ → ℕ
  larger : ℕ → ℕ
  target : ZMod 8
  leftLabels : Finset (ZMod 8)
  rightLabels : Finset (ZMod 8)
  left_zero : 0 ∈ leftLabels
  right_zero : 0 ∈ rightLabels
  omits : target ∉ tripled leftLabels rightLabels
  aperiodic : Aperiodic (tripled leftLabels rightLabels)
  slot_excess : 8 * 179 < 500 * (leftLabels.card + rightLabels.card)
  larger_limit : Tendsto (fun n => (larger n : ℝ) / n) U (𝓝 u)
  labels : ∀ᶠ n : ℕ in U, 8 ∣ leastPositive (S n) ∧ (n : ZMod 8) = target ∧
    (rowResidues (S n) (leastPositive (S n)) (smaller n)).image
      (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 8) = leftLabels ∧
    (rowResidues (S n) (leastPositive (S n)) (larger n)).image
      (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 8) = rightLabels
  budget : ∀ᶠ n : ℕ in U, smaller n ≤ larger n ∧ 3 * (smaller n + larger n) + 1 ≤ n + leastPositive (S n)
  finite_excess : ∀ᶠ n : ℕ in U, (179 / 500 : ℝ) * leastPositive (S n) <
    ((rowResidues (S n) (leastPositive (S n)) (smaller n)).card : ℝ) +
      (rowResidues (S n) (leastPositive (S n)) (larger n)).card

/-- A limiting ramp violation supplies the finite order-eight data. -/
def ActualShortTripledPair.orderEight {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t u : ℝ} (Q : ActualShortTripledPair U S P a t u 8) : ActualOrderEightPair U S u :=
  ⟨Q.smaller, Q.larger, Q.target, Q.leftLabels, Q.rightLabels, Q.left_zero, Q.right_zero, Q.omits,
    Q.aperiodic, by have := Q.slot_excess; omega, Q.larger_limit, Q.labels, Q.budget,
    Q.finite_excess.mono fun n h => (mul_le_mul_of_nonneg_right (by norm_num : (179 / 500 : ℝ) ≤ 4 / 11)
      (Nat.cast_nonneg _)).trans_lt h⟩

/-- The actual order-eight pair has target four and the nested slot pattern
used in its physical comparison. -/
theorem ActualOrderEightPair.orderEight_labels {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {u : ℝ} (Q : ActualOrderEightPair U S u)
    (hclass : ∀ᶠ n : ℕ in U, 420 ∣ n) :
    Q.target = 4 ∧ Q.leftLabels = {0} ∧ (Q.rightLabels.card = 2 ∨ Q.rightLabels.card = 3) ∧
      (∀ r ∈ Q.rightLabels, r ≠ 0 → (4 : ZMod 8) * r = 4) ∧ ∀ r ∈ Q.rightLabels, 4 - r ∉ Q.rightLabels := by
  obtain ⟨n, hn, hbu, -, hbn, hXn, hYn⟩ := (hclass.and (Q.budget.and Q.labels)).exists
  have hxy : (0 : ZMod 8) ∈ Q.leftLabels + Q.rightLabels :=
    Finset.mem_add.mpr ⟨0, Q.left_zero, 0, Q.right_zero, zero_add _⟩
  have hxy₂ : (0 : ZMod 8) ∈ (Q.leftLabels + Q.rightLabels) + (Q.leftLabels + Q.rightLabels) :=
    Finset.mem_add.mpr ⟨0, hxy, 0, hxy, zero_add _⟩
  have hb4 : Q.target = 4 := by
    rw [← hbn]
    apply shortTripled_orderEight_target hn
    intro h8
    apply Q.omits
    rw [← hbn, (ZMod.natCast_eq_zero_iff _ _).mpr h8]
    exact Finset.mem_add.mpr ⟨0, hxy₂, 0, hxy, zero_add _⟩
  have hXY : Q.leftLabels ⊆ Q.rightLabels := by
    rw [← hXn, ← hYn]
    exact Finset.image_subset_image (rowResidues_mono _ _ hbu.1)
  obtain ⟨hr, hk⟩ := tripled_rank_bounds ⟨0, Q.left_zero⟩ ⟨0, Q.right_zero⟩ Q.aperiodic Q.omits
  have hm := Q.omits
  rw [hb4] at hm
  exact ⟨hb4, shortTripled_orderEight_slots Q.left_zero hXY hm (by omega)
    (by have := Q.slot_excess; omega)⟩

/-- The ramp record gives the same order-eight support classification. -/
theorem ActualShortTripledPair.orderEight_labels {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t u : ℝ} (Q : ActualShortTripledPair U S P a t u 8)
    (hclass : ∀ᶠ n : ℕ in U, 420 ∣ n) :
    Q.target = 4 ∧ Q.leftLabels = {0} ∧ (Q.rightLabels.card = 2 ∨ Q.rightLabels.card = 3) ∧
      (∀ r ∈ Q.rightLabels, r ≠ 0 → (4 : ZMod 8) * r = 4) ∧ ∀ r ∈ Q.rightLabels, 4 - r ∉ Q.rightLabels :=
  Q.orderEight.orderEight_labels hclass

/-- An actual order-eleven pair supplies both physical tails required by the
geometric comparison, through the upper endpoint of the joint range. -/
theorem ActualShortTripledPair.profile_le_of_eleven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t u : ℝ} (Q : ActualShortTripledPair U S P a t u 11)
    (hP : StandingProfile U S P a) (hx₀ : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (ha : shortStart ≤ a) (haU : a ≤ highStart) (hbudget : 3 * (t + u) ≤ 1 + a) : P anchor ≤ benchmark := by
  obtain ⟨hcore, hslots⟩ : (Q.leftLabels + Q.rightLabels).card = 4 ∧ Q.leftLabels.card + Q.rightLabels.card = 5 := by
    rcases Q.ranks with h8 | ⟨-, hcore, hslots⟩ | ⟨hdeep, -, -⟩
    · exact ((by decide : (11 : ℕ) ≠ 8) h8).elim
    · exact ⟨hcore, hslots⟩
    · exact ((by decide : 11 ∉ rampTripledDeepOrders) hdeep).elim
  have ha₀ : 0 < a := (by norm_num [shortStart] : 0 < shortStart).trans_le ha
  have hx := Row2.minimumPeriod hP hx₀ ha₀
  have hQ : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 11 ∣ leastPositive (S n) ∧
      (rowResidues (S n) (leastPositive (S n)) (Q.smaller n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 11) = Q.leftLabels ∧
      (rowResidues (S n) (leastPositive (S n)) (Q.larger n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 11) = Q.rightLabels := by
    filter_upwards [hx₀, Q.labels] with n hxₙ hlabel
    exact ⟨hxₙ, hlabel.1, hlabel.2.2⟩
  have hslots' : (Q.leftLabels.card : ℝ) + Q.rightLabels.card = 5 := by exact_mod_cast hslots
  have hsmall : (Q.leftLabels.card : ℝ) + Q.rightLabels.card - 1 ≤ (4 / 11 : ℝ) * (11 : ℕ) := by
    rw [hslots']
    norm_num
  let D := Q.leftLabels + Q.rightLabels
  have htail (k : ℕ) (hk : 0 < k) (R : Finset (ZMod 11))
      (hR : sumFinset (fun _ : Fin k => D) = R) {K : ℝ} (hK : (k : ℝ) * (t + u) < K) :
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, K * n ≤ z → (z : ZMod 11) ∈ R → z ∈ S n := by
    have hmem : ∀ᶠ n : ℕ in U, ∀ r ∈ R, ∀ z : ℕ, (z : ZMod 11) = r → K * n ≤ z → z ∈ S n := by
      refine R.eventually_all.mpr fun r hr => ?_
      have hR' : r ∈ sumFinset (fun _ : Fin k => Q.leftLabels + Q.rightLabels) := by rwa [← hR] at hr
      have hl := (repeated_core_profile_tails Q.order_pos hx hP.le_atTop Q.smaller_limit Q.larger_limit
        Q.left_mass Q.right_mass hQ hsmall Q.excess hk hR').1
      have heq : (k : ℝ) * (t + u) + (K - k * (t + u)) = K := by ring
      have hrun := hl _ (sub_pos.mpr hK)
      rw [heq] at hrun
      simpa only [one_mul] using hrun
    filter_upwards [hmem] with n hn z hz hr
    exact hn _ hr z rfl hz
  have haU' : a ≤ 1223 / 29260 := haU
  have hcut : t + u < (7 / 20 : ℝ) := by linarith only [haU', hbudget]
  have hOne : sumFinset (fun _ : Fin 1 => D) = D := by
    change (0 : Finset (ZMod 11)) + D = D
    simp
  have hTwo : sumFinset (fun _ : Fin 2 => D) = D + D := by
    change (0 : Finset (ZMod 11)) + D + D = D + D
    simp
  have hOneTail := htail 1 (by decide) D hOne (K := 7 / 20) (by simpa using hcut)
  have hTwoTail := htail 2 (by decide) (D + D) hTwo (K := 7 / 10) (by
    norm_num
    linarith only [hcut])
  have hFull : ∀ᶠ n : ℕ in U, ShortElevenTails (S n) n D := by
    filter_upwards [hOneTail, hTwoTail] with n h1 h2
    refine ⟨fun z hz hr => h1 z ?_ hr, fun z hz hr => h2 z ?_ hr⟩
    · have h : (7 : ℝ) * n ≤ 20 * z := by exact_mod_cast hz
      linarith only [h]
    · have h : (7 : ℝ) * n ≤ 10 * z := by exact_mod_cast hz
      linarith only [h]
  have hzero : (0 : ZMod 11) ∈ D := Finset.mem_add.mpr ⟨0, Q.left_zero, 0, Q.right_zero, zero_add _⟩
  have hperiod : ∀ᶠ n : ℕ in U, (leastPositive (S n) : ZMod 11) = 0 :=
    Q.labels.mono fun _ h => (ZMod.natCast_eq_zero_iff _ _).mpr h.1
  exact orderEleven_profile_le hP ha haU hzero hcore Q.omits (Q.labels.mono fun _ h => h.2.1) hperiod hFull

namespace Joint

/-- The remaining physical comparison is tested on the actual trimmed pair,
with its order and both input supports fixed. -/
def ReducedRampTripledGate : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t u : ℝ} {e : ℕ},
    StandingProfile U S P a → (∀ᶠ n : ℕ in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
    shortStart ≤ a → a ≤ highStart → benchmark < P anchor →
    0 ≤ t → t ≤ u → u ≤ right → 3 * (t + u) ≤ 1 + a →
    ActualShortTripledPair U S P a t u e → e ≠ 11 → P anchor ≤ benchmark

/-- The order-eleven comparison converts the remaining actual cases into the
ordinary all-420 tripled-pair gate. -/
theorem RampTripledGate.of_reduced (hred : ReducedRampTripledGate) : RampTripledGate := by
  intro U S P a hP hclass ha haU hex s v hs hsU hv hvU hb
  have ha₀ : 0 < a := (by norm_num [shortStart] : 0 < shortStart).trans_le ha
  have ordered (t u : ℝ) (ht : 0 ≤ t) (htu : t ≤ u) (hu : u ≤ right)
      (hbudget : 3 * (t + u) ≤ 1 + a) : windowMass P a t + windowMass P a u ≤ (4 / 11) * a := by
    by_contra! hviol
    obtain ⟨e, ⟨Q⟩⟩ := exists_actualShortTripledPair hP ha₀ hclass ht htu hbudget hviol
    apply (not_le_of_gt hex)
    by_cases he : e = 11
    · subst e
      exact Q.profile_le_of_eleven hP (hclass.mono fun _ h => h.2) ha haU hbudget
    · exact hred hP hclass ha haU hex ht htu hu hbudget Q he
  rcases le_total s v with hsv | hvs
  · exact ordered s v hs hsv hvU (by simpa using hb)
  · rw [add_comm]
    exact ordered v s hv hvs hsU (by simpa [add_comm] using hb)

/-- The remaining order-eight comparison, stated on the same actual pair
that determines the smaller and larger projected samples. -/
def RampOrderEightGate : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t u : ℝ},
    StandingProfile U S P a → (∀ᶠ n : ℕ in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
    shortStart ≤ a → a ≤ highStart → benchmark < P anchor →
    0 ≤ t → t ≤ u → u ≤ right → 3 * (t + u) ≤ 1 + a →
    ActualShortTripledPair U S P a t u 8 → P anchor ≤ benchmark

private theorem rampTripledDeepOrders_not_dvd : ∀ e : Fin 44,
    e.val ∈ rampTripledDeepOrders → ¬ e.val ∣ 4620 := by decide +kernel

/-- The existing deep comparison applies directly to every remaining order
apart from eight. -/
theorem ReducedRampTripledGate.of_deep_and_eight (hdeep : DeepTripledGate)
    (h8 : RampOrderEightGate) : ReducedRampTripledGate := by
  intro U S P a t u e hP hclass ha haU hex ht htu hu hb Q he11
  rcases Q.ranks with he | ⟨he, -, -⟩ | ⟨horder, -, -⟩
  · subst e
    exact h8 hP hclass ha haU hex ht htu hu hb Q
  · exact (he11 he).elim
  · have he : ¬ e ∣ 4620 := rampTripledDeepOrders_not_dvd ⟨e, Q.order_lt⟩ horder
    have hQ := Q.budget.and Q.quotient
    have hactual : ∀ᶠ n : ℕ in U, Q.smaller n ≤ Q.larger n ∧
        3 * (Q.smaller n + Q.larger n) + 1 ≤ n + leastPositive (S n) ∧
        ActualTripledQuotient (S n) n (leastPositive (S n)) e (Q.smaller n) (Q.larger n) :=
      hQ.mono fun _ hn => ⟨hn.1.1, hn.1.2, hn.2⟩
    have haU' : a ≤ (1 - 3 * (921 / 3080 : ℝ)) / 2 := haU.trans (by norm_num [highStart])
    have hbound := hdeep U S P a t u Q.smaller Q.larger e hP hclass hex ha haU' ht htu hu hb
      Q.smaller_limit Q.larger_limit hactual he
    have ha₀ : 0 < a := (by norm_num [shortStart] : 0 < shortStart).trans_le ha
    have hrate := mul_le_mul_of_nonneg_right (by norm_num : (179 / 500 : ℝ) ≤ 4 / 11) ha₀.le
    exact (Q.excess.not_ge (hbound.trans hrate)).elim

end Joint

end Erdos361.Row20
