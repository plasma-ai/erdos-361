module

public import Erdos361.UpperBound.Shared.Basic
public import OpenMathAgents.Kneser
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Data.Finset.Lattice.Fold

/-! # Kneser's bound for rectangles in a Hall graph -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row0

open OpenMathAgents (addStab subFin)

/-- The rectangle cap at group order `e` and support rank `r`. -/
def hallRectangleCap (e r : ℕ) : ℕ :=
  max (r + 1) (((Finset.range r).filter fun k => 2 ≤ k ∧ k ∣ e).sup
    (fun k => k * ((r - 1) / k + 1)))

/-- The rectangle cap is monotone in the support rank. -/
theorem hallRectangleCap_mono (e : ℕ) : Monotone (hallRectangleCap e) := by
  intro r r' h
  unfold hallRectangleCap
  apply max_le
  · exact (Nat.add_le_add_right h 1).trans (le_max_left _ _)
  · apply Finset.sup_le
    intro k hk
    obtain ⟨hkr, hk₂⟩ := Finset.mem_filter.mp hk
    have hk' : k ∈ (Finset.range r').filter (fun k => 2 ≤ k ∧ k ∣ e) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hkr).trans_le h), hk₂⟩
    have hvalue : k * ((r - 1) / k + 1) ≤ k * ((r' - 1) / k + 1) :=
      Nat.mul_le_mul_left k
        (Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le_sub_right h 1)) 1)
    exact hvalue.trans ((Finset.le_sup (f := fun k => k * ((r' - 1) / k + 1)) hk').trans
      (le_max_right _ _))

section Stabilizer

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- The finset of the trivial subgroup is `{0}`. -/
private theorem subFin_bot : subFin (⊥ : AddSubgroup G) = {0} := by
  ext x
  simp

/-- Kneser bounds the total rank of a nonempty pair by the sumset and its stabilizer. -/
theorem hallRect_card_le_add_stabilizer {X Y : Finset G} (hX : X.Nonempty) (hY : Y.Nonempty) :
    X.card + Y.card ≤ (X + Y).card + (subFin (addStab (X + Y))).card := by
  let H := addStab (X + Y)
  have hmono (A : Finset G) : A.card ≤ (A + subFin H).card := by
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_add.mpr ⟨x, hx, 0, OpenMathAgents.zero_mem_subFin H, add_zero x⟩
  exact (Nat.add_le_add (hmono X) (hmono Y)).trans (OpenMathAgents.kneser_two X Y hX hY)

/-- A rectangle exceeding the trivial-stabilizer cap contains full cosets of a nontrivial
stabilizer in its sumset. Its sumset lies strictly inside the ambient aperiodic support. -/
theorem hallRectangle_stabilizer {C X Y : Finset G} (hC : Aperiodic C)
    (hX : X.Nonempty) (hY : Y.Nonempty) (hXY : X + Y ⊆ C)
    (hlarge : C.card + 1 < X.card + Y.card) :
    let H := addStab (X + Y)
    let k := (subFin H).card
    2 ≤ k ∧ k ∣ Fintype.card G ∧ k ∣ (X + Y).card ∧ (X + Y).card < C.card ∧
      X.card + Y.card ≤ (X + Y).card + k := by
  dsimp only
  let H := addStab (X + Y)
  have hkbound := hallRect_card_le_add_stabilizer hX hY
  change X.card + Y.card ≤ (X + Y).card + (subFin H).card at hkbound
  have hle := Finset.card_le_card hXY
  have hk : 2 ≤ (subFin H).card := by omega
  have huniv : subFin (⊤ : AddSubgroup G) = Finset.univ := by
    ext x
    simp
  have hdiv := OpenMathAgents.card_subFin_dvd_of_le (G := G) (H₁ := H) le_top
  rw [huniv, Finset.card_univ] at hdiv
  have hsize := OpenMathAgents.card_of_le_addStab (S := X + Y) (H := H) le_rfl
  have hstrict : (X + Y).card < C.card := by
    by_contra! hbad
    have heq := Finset.eq_of_subset_of_card_le hXY hbad
    have hbot : H = ⊥ := by
      unfold H
      rw [heq]
      exact (Shared.aperiodic_iff_addStab_eq_bot C).mp hC
    rw [hbot, subFin_bot, Finset.card_singleton] at hk
    omega
  refine ⟨hk, hdiv, ?_, hstrict, hkbound⟩
  rw [hsize]
  exact dvd_mul_left _ _

/-- Every rectangle on an aperiodic support has total rank at most `hallRectangleCap`. -/
theorem hallRect_card_bound {C X Y : Finset G} (hC : Aperiodic C)
    (hX : X ⊆ C) (hY : Y ⊆ C) (hXY : X + Y ⊆ C) :
    X.card + Y.card ≤ hallRectangleCap (Fintype.card G) C.card := by
  have hleft : C.card + 1 ≤ hallRectangleCap (Fintype.card G) C.card := le_max_left _ _
  by_cases hlarge : X.card + Y.card ≤ C.card + 1
  · exact hlarge.trans hleft
  have hXne : X.Nonempty := by
    by_contra! hx
    have := Finset.card_le_card hY
    rw [hx, Finset.card_empty] at hlarge
    omega
  have hYne : Y.Nonempty := by
    by_contra! hy
    have := Finset.card_le_card hX
    rw [hy, Finset.card_empty] at hlarge
    omega
  let k := (subFin (addStab (X + Y))).card
  obtain ⟨hk, hkE, hkXY, hstrict, hsum⟩ := hallRectangle_stabilizer hC hXne hYne hXY (by omega)
  change 2 ≤ k at hk
  have hpos : 0 < (X + Y).card := Finset.card_pos.mpr (hXne.add hYne)
  have hkr : k < C.card := (Nat.le_of_dvd hpos hkXY).trans_lt hstrict
  have hmul : (X + Y).card ≤ k * ((C.card - 1) / k) := by
    obtain ⟨q, hq⟩ := hkXY
    rw [hq]
    apply Nat.mul_le_mul_left
    apply (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr
    rw [Nat.mul_comm, ← hq]
    omega
  have hkMem : k ∈ (Finset.range C.card).filter (fun k => 2 ≤ k ∧ k ∣ Fintype.card G) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkr, hk, hkE⟩
  have hcap : k * ((C.card - 1) / k + 1) ≤ hallRectangleCap (Fintype.card G) C.card :=
    (Finset.le_sup (f := fun k => k * ((C.card - 1) / k + 1)) hkMem).trans (le_max_right _ _)
  rw [Nat.mul_add, Nat.mul_one] at hcap
  omega

end Stabilizer

end Erdos361.Row0
