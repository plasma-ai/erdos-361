module

public import Erdos361.UpperBound.Anchors.A15.Tripled
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A15.TripledQuotient
import Erdos361.UpperBound.Anchors.A15.TripledTailLimits
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.T6.PrimePowerTriples
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Row 26: the actual pair of a tripled-gate violation

On multiples of `4620`, a budgeted pair of windows whose masses
exceed `β a` with `β = 48/133` has an eventually fixed stabilizer quotient of the tripled pair
sum. Its order `e` does not divide `4620`, the projected core `C = X + Y` of the two input
supports has aperiodic triple sums omitting the target, and the two Kneser bounds
`|C| ≤ ⌊(e + 1)/3⌋`, `|X| + |Y| ≤ |C| + 1` with `(|X| + |Y|)/e > β` leave order eight or one of
`13, 16, 17, 18, 19, 23, 24, 26, 29, 32, 36, 38, 41, 47`, where both bounds are equalities.
Orders `9` and `27` are excluded since `3 ∣ n` (`no_order9_core`, `no_order27_core`).
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row26

open Shared A15

/-- The orders other than eight of a violating tripled quotient at rate `48/133` on multiples
of `4620`. -/
def tripledOrders : Finset ℕ := {13, 16, 17, 18, 19, 23, 24, 26, 29, 32, 36, 38, 41, 47}

/-- The rank conditions of a violating quotient: order eight, or a listed order at which the
core and the two inputs saturate both Kneser bounds. -/
def TripledRanks (e r k : ℕ) : Prop :=
  e = 8 ∨ (e ∈ tripledOrders ∧ r = (e + 1) / 3 ∧ k = r + 1)

private theorem check_tripled_order : ∀ e : Fin 51, 0 < e.val → ¬ e.val ∣ 4620 →
    48 * e.val < 133 * ((e.val + 1) / 3 + 1) → e.val = 8 ∨ e.val = 9 ∨ e.val = 27 ∨
      (e.val ∈ tripledOrders ∧ 133 * ((e.val + 1) / 3) ≤ 48 * e.val) := by
  decide +kernel

/-- The listed orders do not divide `4620` and lie below `51`. -/
theorem tripledOrders_spec {e : ℕ} (he : e ∈ tripledOrders) :
    0 < e ∧ e < 51 ∧ ¬ e ∣ 4620 ∧ 133 * ((e + 1) / 3) ≤ 48 * e := by
  have h : ∀ e ∈ tripledOrders, 0 < e ∧ e < 51 ∧ ¬ e ∣ 4620 ∧ 133 * ((e + 1) / 3) ≤ 48 * e := by
    decide +kernel
  exact h e he

private theorem finite_tripled_quotient {S : AddSubmonoid ℕ} {n x T V : ℕ}
    (hn : n ∉ S) (hx : x ∈ S) (hx₀ : 0 < x) (hclass : 4620 ∣ n)
    (hbudget : 3 * (T + V) + 1 ≤ n + x)
    (hviol : (48 / 133 : ℝ) * x < (rowResidues S x T).card + (rowResidues S x V).card) :
    ∃ e, e < 51 ∧ ¬ e ∣ 4620 ∧ ActualTripledQuotient S n x e T V ∧
      let X := (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)
      let Y := (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod e)
      TripledRanks e (X + Y).card (X.card + Y.card) ∧ 48 * e < 133 * (X.card + Y.card) := by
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
  have he4620 : ¬ e ∣ 4620 := by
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
  have hlarge : 48 * e < 133 * (X.card + Y.card) := by
    have h := mul_lt_mul_of_pos_left hviol (show (0 : ℝ) < e by exact_mod_cast he₀)
    have h' : (48 * (e : ℝ)) * x < (133 * ((X.card : ℝ) + Y.card)) * x := by
      linarith only [h, hcx, hcy]
    exact_mod_cast (lt_of_mul_lt_mul_right h' (Nat.cast_nonneg x))
  obtain ⟨hr, hk⟩ := tripled_rank_bounds ⟨0, hX⟩ ⟨0, hY⟩ haper hmiss
  have hel : e < 51 := by omega
  refine ⟨e, hel, he4620, hrecord, ?_, hlarge⟩
  change TripledRanks e (X + Y).card (X.card + Y.card)
  have hcap : 48 * e < 133 * ((e + 1) / 3 + 1) := by omega
  have hn₃ := (by decide : 3 ∣ 4620).trans hclass
  rcases check_tripled_order ⟨e, hel⟩ he₀ he4620 hcap with h8 | h9 | h27 | ⟨hord, hsat⟩
  · exact Or.inl h8
  · change e = 9 at h9
    subst e
    exact (hmiss (no_order9_core (X + Y) hn₃ (by omega))).elim
  · change e = 27 at h27
    subst e
    exact (hmiss (no_order27_core (X + Y) hn₃ (by omega))).elim
  · change 133 * ((e + 1) / 3) ≤ 48 * e at hsat
    exact Or.inr ⟨hord, by omega, by omega⟩

/-- A strict excess of a budgeted window pair over `48/133` of the minimum scale, realized by
one eventually constant quotient and two inward-trimmed finite samples. All cutoffs, masses
and labels refer to the same pair. -/
structure TripledPair (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ)
    (a t u : ℝ) (e : ℕ) where
  smaller : ℕ → ℕ
  larger : ℕ → ℕ
  target : ZMod e
  leftLabels : Finset (ZMod e)
  rightLabels : Finset (ZMod e)
  order_pos : 0 < e
  order_lt : e < 51
  order_not_dvd : ¬ e ∣ 4620
  left_zero : 0 ∈ leftLabels
  right_zero : 0 ∈ rightLabels
  omits : target ∉ tripled leftLabels rightLabels
  aperiodic : Aperiodic (tripled leftLabels rightLabels)
  ranks : TripledRanks e (leftLabels + rightLabels).card (leftLabels.card + rightLabels.card)
  slot_excess : 48 * e < 133 * (leftLabels.card + rightLabels.card)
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
  quotient : ∀ᶠ n : ℕ in U,
    ActualTripledQuotient (S n) n (leastPositive (S n)) e (smaller n) (larger n)
  budget : ∀ᶠ n : ℕ in U,
    smaller n ≤ larger n ∧ 3 * (smaller n + larger n) + 1 ≤ n + leastPositive (S n)
  excess : (48 / 133 : ℝ) * a < windowMass P a t + windowMass P a u
  finite_excess : ∀ᶠ n : ℕ in U, (48 / 133 : ℝ) * leastPositive (S n) <
    ((rowResidues (S n) (leastPositive (S n)) (smaller n)).card : ℝ) +
      (rowResidues (S n) (leastPositive (S n)) (larger n)).card

/-- **The actual tripled pair.** On multiples of `4620`, a budgeted pair of windows through
`t ≤ u` whose masses exceed `48a/133` produces a fixed actual pair. -/
theorem exists_tripledPair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (ht : 0 ≤ t) (htu : t ≤ u) (hbudget : 3 * (t + u) ≤ 1 + a)
    (hviol : (48 / 133 : ℝ) * a < windowMass P a t + windowMass P a u) :
    ∃ e, Nonempty (TripledPair U S P a t u e) := by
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
  have hmass' := ((hmass 0).add (hmass 1)).sub (hx.tendsto.const_mul (48 / 133 : ℝ))
  have hbig := hmass'.eventually (lt_mem_nhds (sub_pos.mpr hviol))
  have hfinite : ∀ᶠ n in U, (48 / 133 : ℝ) * (x n : ℝ) <
      ((rowResidues (S n) (x n) (W 0 n)).card : ℝ) + (rowResidues (S n) (x n) (W 1 n)).card := by
    filter_upwards [hbig, hP.le_atTop (eventually_gt_atTop 0)] with n hgt hn₀
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hgt' := sub_pos.mp hgt
    rwa [← mul_div_assoc, ← add_div, div_lt_div_iff_of_pos_right hn'] at hgt'
  let good (n e : ℕ) := e < 51 ∧ ¬ e ∣ 4620 ∧
    ActualTripledQuotient (S n) n (x n) e (W 0 n) (W 1 n) ∧
    let X := (rowResidues (S n) (x n) (W 0 n)).image (ZMod.cast : ZMod (x n) → ZMod e)
    let Y := (rowResidues (S n) (x n) (W 1 n)).image (ZMod.cast : ZMod (x n) → ZMod e)
    TripledRanks e (X + Y).card (X.card + Y.card) ∧ 48 * e < 133 * (X.card + Y.card)
  have hev : ∀ᶠ n in U, ∃ e, good n e := by
    filter_upwards [hclass, hP.omits, hx.mem, hbud, hfinite] with n hn hom hxn hbu hv
    exact finite_tripled_quotient hom hxn hn.2 hn.1 hbu.2 hv
  classical
  let eₙ (n : ℕ) : ℕ := if h : ∃ e, good n e then h.choose else 0
  have hgood : ∀ᶠ n in U, good n (eₙ n) := by
    filter_upwards [hev] with n hn
    rw [show eₙ n = hn.choose from dite_eq_left hn]
    exact hn.choose_spec
  have hstop : ∀ᶠ n in U, eₙ n ≤ 50 := hgood.mono fun _ h => Nat.le_of_lt_succ h.1
  obtain ⟨e, -, hconst⟩ := boundedEventuallyConst U eₙ 50 hstop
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
  change TripledRanks e (Xn + Yn).card (Xn.card + Yn.card) ∧
    48 * e < 133 * (Xn.card + Yn.card) at hranks
  rw [hXn', hYn'] at hranks
  exact ⟨e, ⟨W 0, W 1, b, X, Y, hn.2.2.1.1, hn.1, hn.2.1, hX, hY, hmiss, haper, hranks.1,
    hranks.2, hlim 0, hlim 1, hmass 0, hmass 1, hlabels, hQ, hbud, hviol, hfinite⟩⟩

/-- Outside order eight, the core of an actual pair has `⌊(e + 1)/3⌋` labels and the inputs
occupy one more slot. -/
theorem TripledPair.saturated {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} {e : ℕ} (Q : TripledPair U S P a t u e) (he : e ≠ 8) :
    e ∈ tripledOrders ∧ (Q.leftLabels + Q.rightLabels).card = (e + 1) / 3 ∧
      Q.leftLabels.card + Q.rightLabels.card = (e + 1) / 3 + 1 := by
  rcases Q.ranks with h8 | ⟨hord, hr, hk⟩
  · exact (he h8).elim
  · exact ⟨hord, hr, hk.trans (by rw [hr])⟩

end Erdos361.Row26
