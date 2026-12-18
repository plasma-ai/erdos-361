module

public import Erdos361.Exact.ElevenRampCost
public import Erdos361.Exact.FinalSwitchFloors
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Two free summands on the ramps modulo eleven and thirteen

Reflect the second class about K/2 and count the common sites.
For two copies of one class, only the midpoint can repeat a term.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- With c extra steps in the target, more than c sites coincide.
Taking c = 1 leaves a pair away from the midpoint. -/
private theorem final_ramp_overlap {X Y : Finset ℕ} {p M x y a b K c : ℕ}
    (hp : p = 11 ∨ p = 13)
    (hx : x ∈ X) (hy : y ∈ Y)
    (hX : ∀ u ∈ X, x ≤ u ∧ u ≤ M ∧ u ≡ x [MOD p])
    (hY : ∀ u ∈ Y, y ≤ u ∧ u ≤ M ∧ u ≡ y [MOD p])
    (ha : a + p * X.card = x + p * ((M - x) / p + 1))
    (hb : b + p * Y.card = y + p * ((M - y) / p + 1))
    (hmod : K ≡ x + y [MOD p]) (hlo : a + b + p * c ≤ K)
    (hhi : K ≤ M + x ∧ K ≤ M + y)
    (hbad : ∀ u ∈ X, ∀ v ∈ Y, u + v = K → 0 < c ∧ u = v) : False := by
  let T := x + p * ((M - x) / p)
  let U := y + p * ((M - y) / p)
  have hxM := (hX x hx).2.1
  have hyM := (hY y hy).2.1
  have hT : T ≡ x [MOD p] := by simp [T, Nat.ModEq]
  have hU : U ≡ y [MOD p] := by simp [U, Nat.ModEq]
  have hleft : K ≤ x + U := (hmod.trans ((Nat.ModEq.refl x).add hU.symm)).le_of_lt_add
    (by unfold U; rcases hp with rfl | rfl <;> omega)
  have hright : K ≤ T + y := (hmod.trans (hT.symm.add (Nat.ModEq.refl y))).le_of_lt_add
    (by unfold T; rcases hp with rfl | rfl <;> omega)
  let f (u : ℕ) := (u + U - K) / p
  let g (v : ℕ) := (U - v) / p
  have hf (u : ℕ) (hu : u ∈ X) : p * f u + K = u + U ∧ u ≤ T := by
    obtain ⟨hux, huM, hum⟩ := hX u hu
    have hd := (hmod.trans (hum.add hU).symm).dvd'
    unfold f
    rw [Nat.mul_div_cancel' hd]
    exact ⟨by omega, (hum.trans hT.symm).le_of_lt_add
      (by unfold T; rcases hp with rfl | rfl <;> omega)⟩
  have hg (v : ℕ) (hv : v ∈ Y) : p * g v + v = U ∧ y ≤ v := by
    obtain ⟨hvy, hvM, hvm⟩ := hY v hv
    have hm := hvm.trans hU.symm
    unfold g
    rw [Nat.mul_div_cancel' hm.dvd']
    exact ⟨Nat.sub_add_cancel (hm.le_of_lt_add
      (by unfold U; rcases hp with rfl | rfl <;> omega)), hvy⟩
  have hinjf : (X : Set ℕ).InjOn f := by
    intro u hu v hv he
    have := (hf u hu).1
    have := (hf v hv).1
    rcases hp with rfl | rfl <;> omega
  have hinjg : (Y : Set ℕ).InjOn g := by
    intro u hu v hv he
    have := (hg u hu).1
    have := (hg v hv).1
    rcases hp with rfl | rfl <;> omega
  have hsub : X.image f ∪ Y.image g ⊆ Finset.Icc 0 ((T + U - K) / p) := by
    intro z hz
    apply Finset.mem_Icc.mpr
    refine ⟨Nat.zero_le _, ?_⟩
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      have := hf u hu
      rcases hp with rfl | rfl <;> omega
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
      have := hg v hv
      rcases hp with rfl | rfl <;> omega
  have hmid : X.image f ∩ Y.image g ⊆ Finset.Ico (f (K / 2)) (f (K / 2) + c) := by
    intro z hz
    obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp h₂
    have hs : u + v = K := by
      have := (hf u hu).1
      have := (hg v hv).1
      rcases hp with rfl | rfl <;> omega
    obtain ⟨hc, huv⟩ := hbad u hu v hv hs
    rw [show u = K / 2 by omega, Finset.mem_Ico]
    omega
  have hsize := Finset.card_union_add_card_inter (X.image f) (Y.image g)
  rw [Finset.card_image_of_injOn hinjf, Finset.card_image_of_injOn hinjg] at hsize
  have htotal := Finset.card_le_card hsub
  have hinter := Finset.card_le_card hmid
  rw [Nat.card_Icc] at htotal
  rw [Nat.card_Ico] at hinter
  unfold T U at htotal
  rcases hp with rfl | rfl <;> omega

/-- An extra step ensures distinct summands for two copies of one label. -/
theorem final_ramp_pair {X Y : Finset ℕ} {p M x y a b K c : ℕ}
    (hp : p = 11 ∨ p = 13) (hx : x ∈ X) (hy : y ∈ Y)
    (hX : ∀ u ∈ X, x ≤ u ∧ u ≤ M ∧ u ≡ x [MOD p])
    (hY : ∀ u ∈ Y, y ≤ u ∧ u ≤ M ∧ u ≡ y [MOD p])
    (ha : a + p * X.card = x + p * ((M - x) / p + 1))
    (hb : b + p * Y.card = y + p * ((M - y) / p + 1))
    (hmod : K ≡ x + y [MOD p]) (hlo : a + b + p * c ≤ K)
    (hhi : K ≤ M + x ∧ K ≤ M + y)
    (hd : ∀ u ∈ X, u ∈ Y → 0 < c) :
    ∃ u ∈ X, ∃ v ∈ Y, u ≠ v ∧ u + v = K := by
  by_contra h
  apply final_ramp_overlap hp hx hy hX hY ha hb hmod hlo hhi
  intro u hu v hv he
  by_cases hne : u = v
  · subst v
    exact ⟨hd _ hu hv, rfl⟩
  · exact (h ⟨u, hu, v, hv, hne, he⟩).elim

def finalRampClass (A : Finset ℕ) (p v j : ℕ) : Finset ℕ :=
  A.filter (fun y => y ≡ j * v [MOD p])

def finalRampExcess (A : Finset ℕ) (p v M j : ℕ) : ℤ :=
  ((finalRampClass A p v j).card : ℤ) - (((M - j * v) / p : ℕ) : ℤ)

/-- Count the available sites in a progression beginning at x. -/
private theorem final_ramp_top {X : Finset ℕ} {p M x : ℕ} (hp : p = 11 ∨ p = 13)
    (hX : ∀ u ∈ X, x ≤ u ∧ u ≤ M ∧ u ≡ x [MOD p]) :
    X.card ≤ (M - x) / p + 1 := by
  rw [← Finset.card_range ((M - x) / p + 1)]
  refine Finset.card_le_card_of_injOn (fun u => (u - x) / p) ?_ ?_
  · intro u hu
    obtain ⟨hx, hM, _⟩ := hX u hu
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right hM _)))
  · intro u hu y hy he
    obtain ⟨hu, _, hum⟩ := hX u hu
    obtain ⟨hy, _, hym⟩ := hX y hy
    dsimp at he
    unfold Nat.ModEq at hum hym
    rcases hp with rfl | rfl <;> omega

/-- The bound for the least term and the exact count of vacant sites
above it, written in terms of the excess of the whole class. -/
theorem final_ramp_rank {p v M j : ℕ} {A : Finset ℕ} (hp : p = 11 ∨ p = 13)
    (hA : A ⊆ Finset.Icc 1 M)
    (hj : j * v ≤ M) (h : 0 < (finalRampClass A p v j).card) :
    ∃ x a : ℕ, x ∈ finalRampClass A p v j ∧
      (∀ y ∈ finalRampClass A p v j, x ≤ y ∧ y ≤ M ∧ y ≡ x [MOD p]) ∧
      a + p * (finalRampClass A p v j).card = x + p * ((M - x) / p + 1) ∧ x ≤ a ∧
      (a : ℤ) = (j * v : ℕ) + p * (1 - finalRampExcess A p v M j) := by
  let X := finalRampClass A p v j
  let x := X.min' (Finset.card_pos.mp h)
  have hx : x ∈ X := X.min'_mem _
  have hmod := (Finset.mem_filter.mp hx).2
  have hX : ∀ y ∈ X, x ≤ y ∧ y ≤ M ∧ y ≡ x [MOD p] := by
    intro y hy
    obtain ⟨hyA, hym⟩ := Finset.mem_filter.mp hy
    exact ⟨X.min'_le y hy, (Finset.mem_Icc.mp (hA hyA)).2, hym.trans hmod.symm⟩
  have htop := final_ramp_top hp hX
  have hxM := (hX x hx).2.1
  let a := x + p * ((M - x) / p + 1) - p * X.card
  refine ⟨x, a, hx, hX, ?_, ?_, ?_⟩
  · change a + p * X.card = _
    unfold a
    rcases hp with rfl | rfl <;> omega
  · unfold a
    rcases hp with rfl | rfl <;> omega
  · change x ≡ j * v [MOD p] at hmod
    unfold Nat.ModEq at hmod
    unfold finalRampExcess
    change (a : ℤ) = (j * v : ℕ) + p * (1 - ((X.card : ℤ) - _))
    unfold a
    rcases hp with rfl | rfl <;> omega

end Erdos361.Reciprocal
