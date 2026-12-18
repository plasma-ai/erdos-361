module

public import Erdos361.UpperBound.General.PrimeConductor
public import Erdos361.UpperBound.Anchors.ConductorTail
import Erdos361.UpperBound.General.ConductorBounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-! # Conductor comparisons at orders eight, nine and primes

A full tail of multiples of a quotient order `e` from height `D` bounds the zero label by
`max (s - D/2) (D/2)`. Every word of positive nonzero labels hitting the target then costs at
least `T = 1 - D` in vacancy. At orders eight and nine this leaves at most two or one nonzero
labels, each of vacancy at least `T/4` or `T/6`. At a prime order the sorted vacancies obey
the rank-word rows, and a lower rank bound for `J` positive labels bounds their total. -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Row19

open Anchors

/-- Every word of positive-mass nonzero labels with sum `b` has total vacancy at least `T`. -/
def ConductorWords {e : ℕ} (s T : ℝ) (b : ZMod e) (μ : ZMod e → ℝ) : Prop :=
  ∀ (h : ℕ) (w : Fin h → ZMod e), (∀ i, w i ≠ 0) → (∀ i, 0 < μ (w i)) → ∑ i, w i = b →
    ∑ i, μ (w i) ≤ h * s - T

/-- A repeated positive label hitting the target obeys its repeated word row. -/
private theorem repeat_le {e : ℕ} {s T : ℝ} {b r : ZMod e} {μ : ZMod e → ℝ}
    (hw : ConductorWords s T b μ) (hr : r ≠ 0) (hμ : 0 < μ r) (h : ℕ) (hsum : h • r = b) :
    h * μ r ≤ h * s - T := by
  have hrow := hw h (fun _ => r) (fun _ => hr) (fun _ => hμ) (by simpa using hsum)
  simpa [Finset.sum_const, nsmul_eq_mul] using hrow

/-- A word of two positive labels hitting the target obeys its row. -/
private theorem pair_le {e : ℕ} {s T : ℝ} {b r t : ZMod e} {μ : ZMod e → ℝ}
    (hw : ConductorWords s T b μ) (hr : r ≠ 0) (ht : t ≠ 0) (hμr : 0 < μ r) (hμt : 0 < μ t)
    (hsum : r + t = b) : μ r + μ t ≤ 2 * s - T := by
  have hrow := hw 2 ![r, t] (by intro i; fin_cases i <;> assumption)
    (by intro i; fin_cases i <;> assumption) (by simpa [Fin.sum_univ_two] using hsum)
  simpa [Fin.sum_univ_two] using hrow

/-- A word of a doubled label and one more positive label hitting the target obeys its row. -/
private theorem triple_le {e : ℕ} {s T : ℝ} {b r t : ZMod e} {μ : ZMod e → ℝ}
    (hw : ConductorWords s T b μ) (hr : r ≠ 0) (ht : t ≠ 0) (hμr : 0 < μ r) (hμt : 0 < μ t)
    (hsum : r + r + t = b) : 2 * μ r + μ t ≤ 3 * s - T := by
  have hrow := hw 3 ![r, r, t] (by intro i; fin_cases i <;> assumption)
    (by intro i; fin_cases i <;> assumption) (by simpa [Fin.sum_univ_three] using hsum)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Nat.cast_ofNat] at hrow
  linarith

/-- A label whose short repetition hits the target carries no mass below the threshold. -/
private theorem zero_of_short {e : ℕ} {s T : ℝ} {b r : ZMod e} {μ : ZMod e → ℝ}
    (hw : ConductorWords s T b μ) (hμ : ∀ r, 0 ≤ μ r) (hr : r ≠ 0) (h : ℕ) (hsum : h • r = b)
    (hsT : h * s < T) : μ r = 0 := by
  refine le_antisymm (le_of_not_gt fun hpos => ?_) (hμ r)
  have hrow := repeat_le hw hr hpos h hsum
  have hh : (0 : ℝ) ≤ h * μ r := mul_nonneg (Nat.cast_nonneg h) (hμ r)
  linarith

/-- Two labels whose short word hits the target are not both positive. -/
private theorem not_both_of_pair {e : ℕ} {s T : ℝ} {b r t : ZMod e} {μ : ZMod e → ℝ}
    (hw : ConductorWords s T b μ) (hr : r ≠ 0) (ht : t ≠ 0) (hsum : r + t = b)
    (hsT : 2 * s < T) : ¬ (0 < μ r ∧ 0 < μ t) := fun ⟨hμr, hμt⟩ => by
  linarith [pair_le hw hr ht hμr hμt hsum]

/-- Two labels whose triple word hits the target are not both positive. -/
private theorem not_both_of_triple {e : ℕ} {s T : ℝ} {b r t : ZMod e} {μ : ZMod e → ℝ}
    (hw : ConductorWords s T b μ) (hr : r ≠ 0) (ht : t ≠ 0) (hsum : r + r + t = b)
    (hsT : 3 * s < T) : ¬ (0 < μ r ∧ 0 < μ t) := fun ⟨hμr, hμt⟩ => by
  linarith [triple_le hw hr ht hμr hμt hsum]

/-- A positive label of repetition `h` has mass at most `s - T / h`. -/
private theorem le_of_repeat {e : ℕ} {s T : ℝ} {b r : ZMod e} {μ : ZMod e → ℝ}
    (hw : ConductorWords s T b μ) (hr : r ≠ 0) (h : ℕ) (hh : 0 < h)
    (hsum : h • r = b) : μ r ≤ max 0 (s - T / h) := by
  by_cases hpos : 0 < μ r
  · have hrow := repeat_le hw hr hpos h hsum
    have hh' : (0 : ℝ) < h := Nat.cast_pos.mpr hh
    refine le_max_of_le_right ?_
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hh']
    linarith
  · exact (le_of_not_gt hpos).trans (le_max_left _ _)

/-- Of two labels that are not both positive, the larger bound covers the pair. -/
private theorem add_le_of_not_both {x y c : ℝ} (hxc : x ≤ c)
    (hyc : y ≤ c) (h : ¬ (0 < x ∧ 0 < y)) : x + y ≤ c := by
  by_cases hx' : 0 < x
  · have : y ≤ 0 := le_of_not_gt fun hy' => h ⟨hx', hy'⟩
    linarith
  · linarith [le_of_not_gt hx']

/-- **Order eight.** For target `4` with `2s < T`, at most one label of each of the pairs
`{1, 3}` and `{5, 7}` is positive, and every positive odd label has mass at most `s - T/4`. -/
theorem orderEight_mass_le {s T : ℝ} {μ : ZMod 8 → ℝ} (hs : 0 ≤ s) (hμ : ∀ r, 0 ≤ μ r)
    (hsT : 2 * s < T) (hw : ConductorWords s T 4 μ) :
    ∑ r, μ r ≤ μ 0 + 2 * max 0 (s - T / 4) := by
  have h2 := zero_of_short hw hμ (r := 2) (by decide) 2 (by decide) hsT
  have h4 := zero_of_short hw hμ (r := 4) (by decide) 1 (by decide) (by norm_num; linarith)
  have h6 := zero_of_short hw hμ (r := 6) (by decide) 2 (by decide) hsT
  have hodd (r : ZMod 8) (hr : r ≠ 0) (h4r : 4 • r = 4) : μ r ≤ max 0 (s - T / 4) := by
    simpa using le_of_repeat hw hr 4 (by norm_num) h4r
  have h13 := add_le_of_not_both (hodd 1 (by decide) (by decide))
    (hodd 3 (by decide) (by decide)) (not_both_of_pair hw (by decide) (by decide) (by decide) hsT)
  have h57 := add_le_of_not_both (hodd 5 (by decide) (by decide))
    (hodd 7 (by decide) (by decide)) (not_both_of_pair hw (by decide) (by decide) (by decide) hsT)
  have huniv : (Finset.univ : Finset (ZMod 8)) = {0, 1, 2, 3, 4, 5, 6, 7} := by decide +kernel
  rw [huniv]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  linarith

/-- **Order nine, target three.** With `3s < T`, only one of the labels `2, 5, 8` survives, with
mass at most `s - T/6`. -/
private theorem orderNine_three_le {s T : ℝ} {μ : ZMod 9 → ℝ} (hs : 0 ≤ s)
    (hμ : ∀ r, 0 ≤ μ r) (hsT : 3 * s < T) (hw : ConductorWords s T 3 μ) :
    ∑ r, μ r ≤ μ 0 + max 0 (s - T / 6) := by
  have h2s : 2 * s < T := by linarith
  have h1 := zero_of_short hw hμ (r := 1) (by decide) 3 (by decide) hsT
  have h3 := zero_of_short hw hμ (r := 3) (by decide) 1 (by decide) (by norm_num; linarith)
  have h4 := zero_of_short hw hμ (r := 4) (by decide) 3 (by decide) hsT
  have h6 := zero_of_short hw hμ (r := 6) (by decide) 2 (by decide) h2s
  have h7 := zero_of_short hw hμ (r := 7) (by decide) 3 (by decide) hsT
  have hsix (r : ZMod 9) (hr : r ≠ 0) (h6r : 6 • r = 3) : μ r ≤ max 0 (s - T / 6) := by
    simpa using le_of_repeat hw hr 6 (by norm_num) h6r
  have hb2 := hsix 2 (by decide) (by decide)
  have hb5 := hsix 5 (by decide) (by decide)
  have hb8 := hsix 8 (by decide) (by decide)
  have h28 := not_both_of_triple hw (r := 2) (t := 8) (by decide) (by decide) (by decide) hsT
  have h25 := not_both_of_triple hw (r := 5) (t := 2) (by decide) (by decide) (by decide) hsT
  have h58 := not_both_of_triple hw (r := 8) (t := 5) (by decide) (by decide) (by decide) hsT
  have hrest : μ 2 + μ 5 + μ 8 ≤ max 0 (s - T / 6) := by
    by_cases p2 : 0 < μ 2
    · have z8 : μ 8 ≤ 0 := le_of_not_gt fun h => h28 ⟨p2, h⟩
      have z5 : μ 5 ≤ 0 := le_of_not_gt fun h => h25 ⟨h, p2⟩
      linarith
    · by_cases p5 : 0 < μ 5
      · have z8 : μ 8 ≤ 0 := le_of_not_gt fun h => h58 ⟨h, p5⟩
        linarith [le_of_not_gt p2]
      · linarith [le_of_not_gt p2, le_of_not_gt p5]
  have huniv : (Finset.univ : Finset (ZMod 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by
    decide +kernel
  rw [huniv]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  linarith

/-- **Order nine, target six.** The labels `1, 4, 7` take the place of `2, 5, 8`. -/
private theorem orderNine_six_le {s T : ℝ} {μ : ZMod 9 → ℝ} (hs : 0 ≤ s)
    (hμ : ∀ r, 0 ≤ μ r) (hsT : 3 * s < T) (hw : ConductorWords s T 6 μ) :
    ∑ r, μ r ≤ μ 0 + max 0 (s - T / 6) := by
  have h2s : 2 * s < T := by linarith
  have h2 := zero_of_short hw hμ (r := 2) (by decide) 3 (by decide) hsT
  have h3 := zero_of_short hw hμ (r := 3) (by decide) 2 (by decide) h2s
  have h5 := zero_of_short hw hμ (r := 5) (by decide) 3 (by decide) hsT
  have h6 := zero_of_short hw hμ (r := 6) (by decide) 1 (by decide) (by norm_num; linarith)
  have h8 := zero_of_short hw hμ (r := 8) (by decide) 3 (by decide) hsT
  have hsix (r : ZMod 9) (hr : r ≠ 0) (h6r : 6 • r = 6) : μ r ≤ max 0 (s - T / 6) := by
    simpa using le_of_repeat hw hr 6 (by norm_num) h6r
  have hb1 := hsix 1 (by decide) (by decide)
  have hb4 := hsix 4 (by decide) (by decide)
  have hb7 := hsix 7 (by decide) (by decide)
  have h71 := not_both_of_triple hw (r := 7) (t := 1) (by decide) (by decide) (by decide) hsT
  have h14 := not_both_of_triple hw (r := 1) (t := 4) (by decide) (by decide) (by decide) hsT
  have h47 := not_both_of_triple hw (r := 4) (t := 7) (by decide) (by decide) (by decide) hsT
  have hrest : μ 1 + μ 4 + μ 7 ≤ max 0 (s - T / 6) := by
    by_cases p1 : 0 < μ 1
    · have z7 : μ 7 ≤ 0 := le_of_not_gt fun h => h71 ⟨h, p1⟩
      have z4 : μ 4 ≤ 0 := le_of_not_gt fun h => h14 ⟨p1, h⟩
      linarith
    · by_cases p4 : 0 < μ 4
      · have z7 : μ 7 ≤ 0 := le_of_not_gt fun h => h47 ⟨p4, h⟩
        linarith [le_of_not_gt p1]
      · linarith [le_of_not_gt p1, le_of_not_gt p4]
  have huniv : (Finset.univ : Finset (ZMod 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by
    decide +kernel
  rw [huniv]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  linarith

/-- **Order nine.** For a target `3` or `6` with `3s < T`, the nonzero labels carry at most
`s - T/6`. -/
theorem orderNine_mass_le {s T : ℝ} {b : ZMod 9} {μ : ZMod 9 → ℝ} (hs : 0 ≤ s)
    (hμ : ∀ r, 0 ≤ μ r) (hsT : 3 * s < T) (hb : b = 3 ∨ b = 6) (hw : ConductorWords s T b μ) :
    ∑ r, μ r ≤ μ 0 + max 0 (s - T / 6) := by
  rcases hb with rfl | rfl
  · exact orderNine_three_le hs hμ hsT hw
  · exact orderNine_six_le hs hμ hsT hw

/-- **Prime orders.** Sort the vacancies of the positive nonzero labels. Cauchy-Davenport makes
every rank word reaching `p - 1` cost one, so a lower rank bound for `J` labels bounds their
total mass by `J s - T L`. -/
theorem prime_mass_le {p : ℕ} [Fact p.Prime] {s T : ℝ} {b : ZMod p} {μ : ZMod p → ℝ}
    (hT : 0 < T) (hμ : ∀ r, 0 ≤ μ r) (hμs : ∀ r, μ r ≤ s)
    (hw : ConductorWords s T b μ) (L : ℕ → ℚ) (hlower : ∀ J ≤ p - 1, PrimeRankLower p J (L J)) :
    ∃ J ≤ p - 1, ∑ r, μ r ≤ μ 0 + J * s - T * L J := by
  classical
  let δ (r : ZMod p) : ℝ := if r = 0 then 0 else if 0 < μ r then (s - μ r) / T else 1
  have hδ0 : δ 0 = 0 := by simp [δ]
  have hδactive (r : ZMod p) (hr : r ≠ 0) (hpos : 0 < μ r) : δ r = (s - μ r) / T := by
    simp [δ, hr, hpos]
  have hδinactive (r : ZMod p) (hr : r ≠ 0) (hpos : ¬ 0 < μ r) : δ r = 1 := by
    simp [δ, hr, hpos]
  have hδ (r : ZMod p) : 0 ≤ δ r := by
    by_cases hr : r = 0
    · simp [hr, hδ0]
    by_cases hpos : 0 < μ r
    · rw [hδactive r hr hpos]
      exact div_nonneg (sub_nonneg.mpr (hμs r)) hT.le
    · simp [hδinactive r hr hpos]
  have hword (k : ℕ) (r : Fin k → ZMod p) (hsum : ∑ i, r i = b) : 1 ≤ ∑ i, δ (r i) := by
    by_cases hbad : ∃ i, r i ≠ 0 ∧ ¬ 0 < μ (r i)
    · obtain ⟨i, hi, hpos⟩ := hbad
      have hi' := Finset.single_le_sum (f := fun j => δ (r j)) (fun j _ => hδ (r j))
        (Finset.mem_univ i)
      rwa [hδinactive _ hi hpos] at hi'
    -- Delete zero slots before using the word rows.
    let I := Finset.univ.filter (fun i => r i ≠ 0)
    let E := (I.equivFinOfCardEq rfl).symm
    let u (i : Fin I.card) := r (E i).1
    have hnonzero (i : Fin I.card) : u i ≠ 0 := (Finset.mem_filter.mp (E i).2).2
    have hpos (i : Fin I.card) : 0 < μ (u i) := by
      by_contra hneg
      exact hbad ⟨(E i).1, hnonzero i, hneg⟩
    have hrestrict {α : Type} [AddCommMonoid α] (f : ZMod p → α) (hf : f 0 = 0) :
        (∑ i, f (u i)) = ∑ i, f (r i) := by
      calc
        _ = ∑ i : I, f (r i.1) := Equiv.sum_comp E _
        _ = ∑ i ∈ I, f (r i) := Finset.sum_coe_sort I (fun i : Fin k => f (r i))
        _ = _ := Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
          have hzero : r i = 0 := by simpa [I] using hi
          rw [hzero, hf]
    have husum : (∑ i, u i) = b := (hrestrict (fun x : ZMod p => x) rfl).trans hsum
    have hrow := hw I.card u hnonzero hpos husum
    have hsumδ : (∑ i, δ (u i)) * T = (I.card : ℝ) * s - ∑ i, μ (u i) := by
      simp_rw [hδactive _ (hnonzero _) (hpos _)]
      rw [← Finset.sum_div, div_mul_cancel₀ _ hT.ne', Finset.sum_sub_distrib]
      simp
    have hone : 1 ≤ ∑ i, δ (u i) := by
      apply (le_of_mul_le_mul_right · hT)
      rw [one_mul, hsumδ]
      linarith only [hrow]
    rw [← hrestrict δ hδ0]
    exact hone
  -- Sort the positive nonzero labels by vacancy.
  let Q := Finset.univ.filter (fun r : ZMod p => r ≠ 0 ∧ 0 < μ r)
  have hnot₀ : 0 ∉ Q := by simp [Q]
  have hJ : Q.card ≤ p - 1 := by
    have hsub : Q ⊆ Finset.univ.erase 0 := by
      intro r hr
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hr).2.1, Finset.mem_univ _⟩
    have h := Finset.card_le_card hsub
    simpa only [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ,
      ZMod.card] using h
  let E := (Q.equivFinOfCardEq rfl).symm
  let raw (i : Fin Q.card) := δ (E i).1
  let σ := Tuple.sort raw
  let r (i : Fin Q.card) := (E (σ i)).1
  let v (i : Fin Q.card) := δ (r i)
  have hinj : Function.Injective r := Subtype.val_injective.comp (E.injective.comp σ.injective)
  have hmono : Monotone v := Tuple.monotone_sort raw
  have hrank (m : ℕ) (hm : 1 ≤ m) (j : Fin m → Fin Q.card)
      (hj : p - 1 ≤ ∑ i, ((j i).val + 1)) : 1 ≤ ∑ i, v (j i) := by
    let A (i : Fin m) := insert 0 ((Finset.Iic (j i)).image r)
    have hzero (i : Fin m) : (0 : ZMod p) ∈ A i := Finset.mem_insert_self _ _
    have hcard (i : Fin m) : (j i).val + 1 + 1 ≤ (A i).card := by
      have hno : 0 ∉ (Finset.Iic (j i)).image r := by
        intro hi
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hi
        exact hnot₀ (ht ▸ (E (σ t)).2)
      change _ ≤ (insert 0 ((Finset.Iic (j i)).image r)).card
      rw [Finset.card_insert_of_notMem hno, Finset.card_image_of_injective _ hinj, Fin.card_Iic]
    have hcost (i : Fin m) (z : ZMod p) (hz : z ∈ A i) : δ z ≤ v (j i) := by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rw [hδ0]
        exact hδ _
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
        exact hmono (Finset.mem_Iic.mp ht)
    exact one_le_cost_of_primeRankWord A b (fun i => (j i).val + 1) δ (fun i => v (j i))
      hm hzero hcard hj hcost (hword m)
  have hlow := hlower Q.card hJ v hmono (fun i => hδ (r i)) hrank
  have hsumδ : ∑ q ∈ Q, δ q = ∑ i, v i := by
    rw [← Finset.sum_coe_sort]
    exact (Equiv.sum_comp (σ.trans E) (fun q : Q => δ q.1)).symm
  have hbalance (q : ZMod p) (hq : q ∈ Q) : μ q = s - T * δ q := by
    obtain ⟨hq₀, hqpos⟩ := (Finset.mem_filter.mp hq).2
    rw [hδactive q hq₀ hqpos, mul_div_cancel₀ _ hT.ne']
    ring
  have hmassQ : (∑ q ∈ Q, μ q) = (Q.card : ℝ) * s - T * ∑ i, v i := by
    rw [Finset.sum_congr rfl hbalance, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumδ]
    simp
  have htotal : (∑ q : ZMod p, μ q) = μ 0 + ∑ q ∈ Q, μ q := by
    calc
      _ = ∑ q ∈ insert 0 Q, μ q := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro q _ hq
        have hq₀ : q ≠ 0 := fun h => hq (Finset.mem_insert.mpr (Or.inl h))
        have hqpos : ¬ 0 < μ q := fun h => hq (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₀, h⟩))
        exact le_antisymm (le_of_not_gt hqpos) (hμ q)
      _ = _ := Finset.sum_insert hnot₀
  refine ⟨Q.card, hJ, ?_⟩
  rw [htotal, hmassQ]
  nlinarith only [mul_le_mul_of_nonneg_left hlow hT.le]

/-- The coefficient of the cost threshold for `k` surviving nonzero labels: `k/4` at order
eight, `k/6` at order nine, and the prime rank bound otherwise. -/
noncomputable def conductorRank (e k : ℕ) : ℝ :=
  if e = 8 then k / 4 else if e = 9 then k / 6 else (primeConductorRankBound e k : ℝ)

/-- The largest number of surviving nonzero labels. -/
def conductorTop (e : ℕ) : ℕ :=
  if e = 8 then 2 else if e = 9 then 1 else e - 1

/-- The quotient orders with a conductor comparison: eight, nine, and primes with a checked
lower rank bound. -/
def ConductorOrder (e : ℕ) : Prop :=
  e = 8 ∨ e = 9 ∨ (e.Prime ∧ ∀ J ≤ e - 1, PrimeRankLower e J (primeConductorRankBound e J))

/-- On multiples of `420`, a full zero-label tail at order `e` from height at most `C`
gives a limiting height `D ≤ C` and a number `k` of surviving nonzero labels with
`e P(s) ≤ max (s - D/2) (D/2) + k s - (1 - D) L_e(k)`. -/
theorem profile_le_of_conductor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s C : ℝ} {e : ℕ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (he : ConductorOrder e) (hs : 0 ≤ s) (hC : 0 ≤ C) (hsC : 3 * s + C < 1)
    (htail : LabelTail U S e 0 C) :
    ∃ D : ℝ, ∃ k : ℕ, 0 ≤ D ∧ D ≤ C ∧ k ≤ conductorTop e ∧
      e * P s ≤ max (s - D / 2) (D / 2) + k * s - (1 - D) * conductorRank e k := by
  classical
  have he0 : 0 < e := by
    rcases he with rfl | rfl | ⟨hp, -⟩
    · norm_num
    · norm_num
    · exact hp.pos
  let _ : NeZero e := ⟨he0.ne'⟩
  obtain ⟨b, hb⟩ := eventually_targetLabel U e
  have hb0 : b ≠ 0 := by
    intro h
    subst b
    linarith [one_le_of_labelTail_target hP hb htail]
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U hs e
  obtain ⟨K, D, hD0, hDC, hK, hmiss, htailD⟩ :=
    exists_lastOmittedMultiple U he0 hP.le_atTop hC htail
  have hzero := zeroLabelMass_le_of_lastOmission he0 hP.le_atTop hs hL hK hmiss
  have hzero' : μ 0 ≤ max (s - D / 2) (D / 2) := by
    rcases le_total s D with h | h
    · rw [max_eq_right h] at hzero
      exact le_max_of_le_right (by linarith)
    · rw [max_eq_left h] at hzero
      exact le_max_of_le_left (by linarith)
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have hμ := labelMass_nonneg hL
  have hμs (r : ZMod e) : μ r ≤ s :=
    (labelMass_le_width he0 hP hs hL r).trans (max_le hs (by linarith))
  have hw : ConductorWords s (1 - D) b μ := by
    intro h w _ hpos hsum
    have hrow := labelTailRow hP hL hs he0 hb w hpos hD0
      (by simpa only [hsum, sub_self] using htailD)
    linarith
  have hmass : ∑ r, μ r = e * P s := sum_labelMass hP.toIsProfile hL
  obtain ⟨n, hbn, hdn⟩ := (hb.and h420).exists
  rcases he with rfl | rfl | ⟨hp, hlower⟩
  · have hb4 : b = 4 := by
      have h8 : n % 8 = 0 ∨ n % 8 = 4 := by omega
      rw [← hbn, ← ZMod.natCast_mod n 8]
      rcases h8 with h | h
      · exact absurd (by rw [← hbn, ← ZMod.natCast_mod n 8, h]; rfl) hb0
      · rw [h]
        rfl
    subst hb4
    have hbound := orderEight_mass_le hs hμ (by linarith) hw
    rcases le_total (s - (1 - D) / 4) 0 with h | h
    · refine ⟨D, 0, hD0, hDC, by norm_num [conductorTop], ?_⟩
      rw [max_eq_left h] at hbound
      have hr : conductorRank (8 : ℕ) 0 = 0 := by norm_num [conductorRank]
      rw [hr]
      push_cast at hmass ⊢
      linarith
    · refine ⟨D, 2, hD0, hDC, by norm_num [conductorTop], ?_⟩
      rw [max_eq_right h] at hbound
      have hr : conductorRank (8 : ℕ) 2 = 2 / 4 := by norm_num [conductorRank]
      rw [hr]
      push_cast at hmass ⊢
      linarith
  · have hb36 : b = 3 ∨ b = 6 := by
      have h9 : n % 9 = 0 ∨ n % 9 = 3 ∨ n % 9 = 6 := by omega
      rw [← hbn, ← ZMod.natCast_mod n 9]
      rcases h9 with h | h | h
      · exact absurd (by rw [← hbn, ← ZMod.natCast_mod n 9, h]; rfl) hb0
      · rw [h]
        exact Or.inl rfl
      · rw [h]
        exact Or.inr rfl
    have hbound := orderNine_mass_le hs hμ (by linarith) hb36 hw
    rcases le_total (s - (1 - D) / 6) 0 with h | h
    · refine ⟨D, 0, hD0, hDC, by norm_num [conductorTop], ?_⟩
      rw [max_eq_left h] at hbound
      have hr : conductorRank (9 : ℕ) 0 = 0 := by norm_num [conductorRank]
      rw [hr]
      push_cast at hmass ⊢
      linarith
    · refine ⟨D, 1, hD0, hDC, by norm_num [conductorTop], ?_⟩
      rw [max_eq_right h] at hbound
      have hr : conductorRank (9 : ℕ) 1 = 1 / 6 := by norm_num [conductorRank]
      rw [hr]
      push_cast at hmass ⊢
      linarith
  · have : Fact e.Prime := ⟨hp⟩
    obtain ⟨J, hJ, hbound⟩ := prime_mass_le (by linarith) hμ hμs hw _ hlower
    have he8 : e ≠ 8 := by rintro rfl; exact absurd hp (by norm_num)
    have he9 : e ≠ 9 := by rintro rfl; exact absurd hp (by norm_num)
    refine ⟨D, J, hD0, hDC, by simpa [conductorTop, he8, he9] using hJ, ?_⟩
    simp only [conductorRank, he8, he9, ↓reduceIte]
    linarith

end Erdos361.Row19
