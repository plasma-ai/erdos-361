module

public import Erdos361.UpperBound.Anchors.A15.Tripled
import Erdos361.UpperBound.Rows.T6.TripleFibers
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases

/-! # Actual quotients and rank saturation for the deep tripled gate -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.A15

open Shared
open OpenMathAgents (sumFinset)

private theorem sumFinset_alternating {e : ℕ} (X Y : Finset (ZMod e)) :
    sumFinset (![X, Y, X, Y, X, Y] : Fin 6 → Finset (ZMod e)) = tripled X Y := by
  change 0 + X + Y + X + Y + X + Y = tripled X Y
  simp [tripled, add_assoc]

/-- The budgeted integer word has an actual stabilizer quotient with an aperiodic
image and the full pullback relation. -/
theorem exists_actualTripledQuotient {S : AddSubmonoid ℕ} {n x T V : ℕ}
    (hn : n ∉ S) (hx : x ∈ S) (hx₀ : 0 < x) (hbudget : 3 * (T + V) + 1 ≤ n + x) :
    ∃ e, ActualTripledQuotient S n x e T V := by
  have : NeZero x := ⟨hx₀.ne'⟩
  let cutoffs : Fin 6 → ℕ := ![T, V, T, V, T, V]
  let words : Fin 6 → Finset (ZMod x) := fun i => rowResidues S x (cutoffs i)
  have hnonempty (i : Fin 6) : (words i).Nonempty := ⟨0, zero_mem_rowResidues S x (cutoffs i)⟩
  have hmiss : (n : ZMod x) ∉ sumFinset words := by
    apply wordOmission S n x 6 cutoffs hn hx hx₀
    simp [cutoffs, Fin.sum_univ_six]
    omega
  obtain ⟨e, he, he₀, hpre, hap, -, -, -⟩ := kneserZModQuotient x 6 words (by decide) hnonempty
  let X := rowResidues S x T
  let Y := rowResidues S x V
  let cast : ZMod x → ZMod e := ZMod.cast
  have hwords : words = ![X, Y, X, Y, X, Y] := by
    funext i
    fin_cases i <;> rfl
  have hwords' : (fun i => (words i).image cast) =
      ![X.image cast, Y.image cast, X.image cast, Y.image cast, X.image cast, Y.image cast] := by
    funext i
    fin_cases i <;> rfl
  have hsum : sumFinset words = tripled X Y := by rw [hwords, sumFinset_alternating]
  have hsum' : sumFinset (fun i => (words i).image cast) = tripled (X.image cast) (Y.image cast) := by
    rw [hwords', sumFinset_alternating]
  change ∀ r : ZMod x, r ∈ sumFinset words ↔ cast r ∈ sumFinset (fun i => (words i).image cast) at hpre
  change Aperiodic (sumFinset (fun i => (words i).image cast)) at hap
  have hcast : cast (n : ZMod x) = n := ZMod.cast_natCast he n
  have hmiss' := mt (hpre (n : ZMod x)).mpr hmiss
  rw [hcast, hsum'] at hmiss'
  rw [hsum, hsum'] at hpre
  rw [hsum'] at hap
  exact ⟨e, he₀, he, hmiss', hap, hpre⟩

/-- An aperiodic third power bounds the core rank, and aperiodicity of the core
bounds the total input rank. -/
theorem tripled_rank_bounds {e : ℕ} [NeZero e] {X Y : Finset (ZMod e)} {b : ZMod e}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hap : Aperiodic (tripled X Y)) (hb : b ∉ tripled X Y) :
    (X + Y).card ≤ (e + 1) / 3 ∧ X.card + Y.card ≤ (X + Y).card + 1 := by
  let Q := X + Y
  have hQ := hX.add hY
  have h₃ := sum_card_le_of_aperiodic (k := 3) (by decide) (fun _ => Q) (fun _ => hQ)
    (show Aperiodic (0 + Q + Q + Q) by simpa [tripled, Q] using hap)
  change (∑ _ : Fin 3, Q.card) ≤ (0 + Q + Q + Q).card + (3 - 1) at h₃
  simp only [Fin.sum_univ_three, zero_add] at h₃
  have hlt : (tripled X Y).card < e := by
    simpa only [ZMod.card] using Finset.card_lt_univ_of_notMem hb
  change (Q + Q + Q).card < e at hlt
  refine ⟨show Q.card ≤ (e + 1) / 3 by omega, ?_⟩
  have haper : Aperiodic Q := Aperiodic.of_add (Aperiodic.of_add hap)
  have h₂ := sum_card_le_of_aperiodic (k := 2) (by decide) (![X, Y] : Fin 2 → Finset (ZMod e))
    (fun i => by fin_cases i <;> assumption) (show Aperiodic (0 + X + Y) by simpa [Q] using haper)
  change (∑ i : Fin 2, (![X, Y] i).card) ≤ (0 + X + Y).card + (2 - 1) at h₂
  simpa [Fin.sum_univ_two] using h₂

/-- The candidate orders after rounding the two Kneser bounds at rate `179/500`.
The order-eight branch has its own width argument. -/
def deepTripledOrders : List ℕ := [9, 13, 16, 17, 18, 19, 23, 24, 25, 26, 27, 29, 32, 36, 38, 39, 41, 47, 50, 53]

private theorem check_deepTripledOrders : ∀ e : Fin 55, 0 < e.val → ¬ e.val ∣ 4620 →
    179 * e.val < 500 * ((e.val + 1) / 3 + 1) →
    e.val = 8 ∨ e.val ∈ deepTripledOrders ∧ 500 * ((e.val + 1) / 3) ≤ 179 * e.val := by
  decide +kernel

/-- Outside order eight, a violating rank saturates both Kneser bounds and
belongs to the rounded list. -/
theorem deepTripled_rank_saturated {e r k : ℕ} (he₀ : 0 < e) (he : ¬ e ∣ 4620)
    (hr : r ≤ (e + 1) / 3) (hk : k ≤ r + 1) (hlarge : 179 * e < 500 * k) :
    e = 8 ∨ e ∈ deepTripledOrders ∧ r = (e + 1) / 3 ∧ k = r + 1 := by
  have hel : e < 55 := by omega
  have hwide : 179 * e < 500 * ((e + 1) / 3 + 1) := by omega
  rcases check_deepTripledOrders ⟨e, hel⟩ he₀ he hwide with h | ⟨h, hsmall⟩
  · exact Or.inl h
  · change 500 * ((e + 1) / 3) ≤ 179 * e at hsmall
    exact Or.inr ⟨h, by omega, by omega⟩

/-- The order-39 case of the violating-rank list closes by bounding the three
prime fibers, even if no aperiodicity information is available. -/
theorem no_order39_tripled_rank {n : ℕ} (hn : 4620 ∣ n) {X Y : Finset (ZMod 39)}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hap : Aperiodic (tripled X Y))
    (hb : (n : ZMod 39) ∉ tripled X Y) : X.card + Y.card ≤ 13 := by
  have h := tripled_rank_bounds hX hY hap hb
  have hcore : (X + Y).card < 13 := by
    by_contra! hrank
    exact hb (no_order39_core (X + Y) ((by decide : 3 ∣ 4620).trans hn) hrank)
  omega

end Erdos361.A15
