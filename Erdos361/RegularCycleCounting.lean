module

public import Erdos361.RestrictedAssignments
public import Erdos361.RegularPairRectangle
import Erdos361.CountingSlices
import Erdos361.PatternSlice
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting a fixed pattern inside regular pairs

Fixing all coordinates other than the endpoints of one edge makes every
remaining vertex and edge restriction a rectangle on that pair. The regular
pair discrepancy therefore costs at most one regularity error per edge.
-/

public section

namespace Erdos361

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

private theorem insert_edge_discrepancy
    (G : SimpleGraph V) [DecidableRel G.Adj] (S U : ι → Finset V)
    (hS : ∀ i, (S i).Nonempty) (hUS : ∀ i, U i ⊆ S i)
    (T : Finset (ι × ι)) (i j : ι) (hij : i ≠ j)
    (hsep : ∀ e ∈ T, ¬ ((e.1 = i ∨ e.2 = i) ∧ (e.1 = j ∨ e.2 = j)))
    {ε : ℝ} (hreg : G.IsUniform ε (S i) (S j)) :
    |((patternAssignments G U (insert (i, j) T)).card : ℝ) -
      (G.edgeDensity (S i) (S j) : ℝ) * (patternAssignments G U T).card| ≤
      ε * ∏ l, ((S l).card : ℝ) := by
  classical
  let good (x : (l : ι) → ↥(S l)) :=
    (∀ l, (x l : V) ∈ U l) ∧ ∀ e ∈ T, G.Adj (x e.1) (x e.2)
  let ρ : ℝ := G.edgeDensity (S i) (S j)
  let f (x : (l : ι) → ↥(S l)) : ℝ :=
    if good x then (if G.Adj (x i) (x j) then 1 else 0) - ρ else 0
  have hsum : ((patternAssignments G U (insert (i, j) T)).card : ℝ) -
      ρ * (patternAssignments G U T).card = ∑ x, f x := by
    rw [patternAssignments_card_eq_sum G S U _ hUS,
      patternAssignments_card_eq_sum G S U _ hUS, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have hpred : ((∀ l, (x l : V) ∈ U l) ∧
        ∀ e ∈ insert (i, j) T, G.Adj (x e.1) (x e.2)) ↔ G.Adj (x i) (x j) ∧ good x := by
      simp only [Finset.forall_mem_insert, good]
      tauto
    simp only [hpred, f]
    change (if G.Adj (x i) (x j) ∧ good x then (1 : ℝ) else 0) -
      ρ * (if good x then 1 else 0) =
        (if good x then (if G.Adj (x i) (x j) then 1 else 0) - ρ else 0)
    by_cases hg : good x <;> by_cases he : G.Adj (x i) (x j) <;> simp [hg, he]
  have hslice (x : (l : ι) → ↥(S l)) :
      |∑ a : ↥(S i), ∑ b : ↥(S j), f (Function.update (Function.update x i a) j b)| ≤
      ε * (S i).card * (S j).card := by
    obtain ⟨X, Y, hXY⟩ := exists_pattern_slice_predicates T
      (fun l (a : ↥(S l)) => (a : V) ∈ U l)
      (fun e (a : ↥(S e.1)) (b : ↥(S e.2)) => G.Adj a b) x i j hsep
    have heq (a : ↥(S i)) (b : ↥(S j)) :
        f (Function.update (Function.update x i a) j b) =
        (if X a ∧ Y b then (if G.Adj a b then (1 : ℝ) else 0) - ρ else 0) := by
      have hgood : good (Function.update (Function.update x i a) j b) ↔ X a ∧ Y b := hXY a b
      simp [f, hgood, Function.update_of_ne hij]
    simp_rw [heq]
    exact RegularPair.restricted_sum_discrepancy G hreg X Y
  have hbound := abs_sum_le_of_slices f i j _ hslice
  simp only [Fintype.card_coe, Fintype.card_pi, Nat.cast_prod] at hbound
  have hpos : 0 < ((S i).card : ℝ) * (S j).card :=
    mul_pos (Nat.cast_pos.mpr (hS i).card_pos) (Nat.cast_pos.mpr (hS j).card_pos)
  rw [show (G.edgeDensity (S i) (S j) : ℝ) = ρ from rfl, hsum]
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ ≤ _ := hbound
    _ = _ := by ring

/-- A fixed loopless pattern with at most one orientation per pair has many
assignments respecting the chosen vertex restrictions in dense regular cells.
The cells may have different sizes. -/
theorem regular_pattern_count_lower (G : SimpleGraph V) [DecidableRel G.Adj]
    (S U : ι → Finset V) (E : Finset (ι × ι)) {d τ ε : ℝ}
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hUS : ∀ i, U i ⊆ S i) (hsize : ∀ i, τ * (S i).card ≤ (U i).card)
    (hloop : ∀ e ∈ E, e.1 ≠ e.2) (hrev : ∀ e ∈ E, e.swap ∉ E)
    (hreg : ∀ e ∈ E, G.IsUniform ε (S e.1) (S e.2))
    (hdense : ∀ e ∈ E, d ≤ (G.edgeDensity (S e.1) (S e.2) : ℝ)) :
    (d ^ E.card * τ ^ Fintype.card ι - (E.card : ℝ) * ε) *
      (∏ i, ((S i).card : ℝ)) ≤ ((patternAssignments G U E).card : ℝ) := by
  classical
  by_cases hS : ∀ i, (S i).Nonempty
  swap
  · push Not at hS
    obtain ⟨i, hi⟩ := hS
    have hzero : (∏ l, ((S l).card : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simpa only [hzero, mul_zero] using Nat.cast_nonneg (α := ℝ) (patternAssignments G U E).card
  let err := ε * ∏ i, ((S i).card : ℝ)
  have herr : 0 ≤ err := mul_nonneg hε (Finset.prod_nonneg fun i _ => Nat.cast_nonneg (S i).card)
  have hlower (T : Finset (ι × ι)) (hT : T ⊆ E) :
      d ^ T.card * (∏ i, ((U i).card : ℝ)) - (T.card : ℝ) * err ≤
        (patternAssignments G U T).card := by
    induction T using Finset.induction_on with
    | empty =>
      rw [patternAssignments_card_eq_sum G S U _ hUS]
      simpa using (sum_restricted_assignments S U hUS).ge
    | @insert e T he ih =>
      have heE := hT (Finset.mem_insert_self e T)
      have hTE : T ⊆ E := fun a ha => hT (Finset.mem_insert_of_mem ha)
      have hsep : ∀ a ∈ T, ¬ ((a.1 = e.1 ∨ a.2 = e.1) ∧
          (a.1 = e.2 ∨ a.2 = e.2)) := by
        intro a ha ⟨h1, h2⟩
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact hloop e heE (h1.symm.trans h2)
        · exact he ((Prod.ext h1 h2) ▸ ha)
        · exact hrev e heE ((Prod.ext h2 h1 : a = e.swap) ▸ hTE ha)
        · exact hloop e heE (h1.symm.trans h2)
      have hstep := (abs_le.mp (insert_edge_discrepancy G S U hS hUS T e.1 e.2
        (hloop e heE) hsep (hreg e heE))).1
      have hmain := mul_le_mul_of_nonneg_left (ih hTE) hd
      have hdens := mul_le_mul_of_nonneg_right (hdense e heE)
        (Nat.cast_nonneg (α := ℝ) (patternAssignments G U T).card)
      have hscale := mul_le_mul_of_nonneg_right hd1
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) T.card) herr)
      change -err ≤ _ at hstep
      rw [Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one, pow_succ]
      linarith
  have hmass : τ ^ Fintype.card ι * (∏ i, ((S i).card : ℝ)) ≤ ∏ i, ((U i).card : ℝ) := by
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] using
      (Finset.prod_le_prod₀ (s := Finset.univ)
        (fun i _ => mul_nonneg hτ (Nat.cast_nonneg (S i).card)) (fun i _ => hsize i))
  have hmain := hlower E (fun _ h => h)
  dsimp [err] at hmain
  have := mul_le_mul_of_nonneg_left hmass (pow_nonneg hd E.card)
  linarith

end Erdos361
