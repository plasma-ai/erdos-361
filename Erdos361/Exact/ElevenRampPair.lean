module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Two free summands on the ramp modulo eleven

Reflect the second class about K/2 and count the common sites.
For two copies of one class, only the midpoint can repeat a term.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- With c extra steps in the target, more than c sites coincide.
Taking c = 1 leaves a pair away from the midpoint. -/
private theorem eleven_overlap {X Y : Finset ℕ} {M x y a b K c : ℕ}
    (hx : x ∈ X) (hy : y ∈ Y)
    (hX : ∀ u ∈ X, x ≤ u ∧ u ≤ M ∧ u ≡ x [MOD 11])
    (hY : ∀ u ∈ Y, y ≤ u ∧ u ≤ M ∧ u ≡ y [MOD 11])
    (ha : a + 11 * X.card = x + 11 * ((M - x) / 11 + 1))
    (hb : b + 11 * Y.card = y + 11 * ((M - y) / 11 + 1))
    (hmod : K ≡ x + y [MOD 11]) (hlo : a + b + 11 * c ≤ K)
    (hhi : K ≤ M + x ∧ K ≤ M + y)
    (hbad : ∀ u ∈ X, ∀ v ∈ Y, u + v = K → 0 < c ∧ u = v) : False := by
  let T := x + 11 * ((M - x) / 11)
  let U := y + 11 * ((M - y) / 11)
  have hxM := (hX x hx).2.1
  have hyM := (hY y hy).2.1
  have hT : T ≡ x [MOD 11] := by simp [T, Nat.ModEq]
  have hU : U ≡ y [MOD 11] := by simp [U, Nat.ModEq]
  have hleft : K ≤ x + U := (hmod.trans ((Nat.ModEq.refl x).add hU.symm)).le_of_lt_add
    (by unfold U; omega)
  have hright : K ≤ T + y := (hmod.trans (hT.symm.add (Nat.ModEq.refl y))).le_of_lt_add
    (by unfold T; omega)
  let f (u : ℕ) := (u + U - K) / 11
  let g (v : ℕ) := (U - v) / 11
  have hf (u : ℕ) (hu : u ∈ X) : 11 * f u + K = u + U ∧ u ≤ T := by
    obtain ⟨hux, huM, hum⟩ := hX u hu
    have hd := (hmod.trans (hum.add hU).symm).dvd'
    unfold f
    rw [Nat.mul_div_cancel' hd]
    exact ⟨by omega, (hum.trans hT.symm).le_of_lt_add (by unfold T; omega)⟩
  have hg (v : ℕ) (hv : v ∈ Y) : 11 * g v + v = U ∧ y ≤ v := by
    obtain ⟨hvy, hvM, hvm⟩ := hY v hv
    have hm := hvm.trans hU.symm
    unfold g
    rw [Nat.mul_div_cancel' hm.dvd']
    exact ⟨Nat.sub_add_cancel (hm.le_of_lt_add (by unfold U; omega)), hvy⟩
  have hinjf : (X : Set ℕ).InjOn f := by
    intro u hu v hv he
    have := (hf u hu).1
    have := (hf v hv).1
    omega
  have hinjg : (Y : Set ℕ).InjOn g := by
    intro u hu v hv he
    have := (hg u hu).1
    have := (hg v hv).1
    omega
  have hsub : X.image f ∪ Y.image g ⊆ Finset.Icc 0 ((T + U - K) / 11) := by
    intro z hz
    apply Finset.mem_Icc.mpr
    refine ⟨Nat.zero_le _, ?_⟩
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      have := hf u hu
      omega
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
      have := hg v hv
      omega
  have hmid : X.image f ∩ Y.image g ⊆ Finset.Ico (f (K / 2)) (f (K / 2) + c) := by
    intro z hz
    obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp h₂
    have hs : u + v = K := by
      have := (hf u hu).1
      have := (hg v hv).1
      omega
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
  omega

/-- Two classes supply the required pair once the target covers the holes. -/
theorem eleven_pair {X Y : Finset ℕ} {M x y a b K : ℕ} (hx : x ∈ X) (hy : y ∈ Y)
    (hX : ∀ u ∈ X, x ≤ u ∧ u ≤ M ∧ u ≡ x [MOD 11])
    (hY : ∀ u ∈ Y, y ≤ u ∧ u ≤ M ∧ u ≡ y [MOD 11])
    (ha : a + 11 * X.card = x + 11 * ((M - x) / 11 + 1))
    (hb : b + 11 * Y.card = y + 11 * ((M - y) / 11 + 1))
    (hmod : K ≡ x + y [MOD 11]) (hlo : a + b ≤ K)
    (hhi : K ≤ M + x ∧ K ≤ M + y) : ∃ u ∈ X, ∃ v ∈ Y, u + v = K := by
  by_contra h
  apply eleven_overlap (c := 0) hx hy hX hY ha hb hmod (by omega) hhi
  exact fun u hu v hv he => (h ⟨u, hu, v, hv, he⟩).elim

/-- One extra step ensures the two summands from a single class are distinct. -/
theorem eleven_double {X : Finset ℕ} {M x a K : ℕ} (hx : x ∈ X)
    (hX : ∀ u ∈ X, x ≤ u ∧ u ≤ M ∧ u ≡ x [MOD 11])
    (ha : a + 11 * X.card = x + 11 * ((M - x) / 11 + 1))
    (hmod : K ≡ 2 * x [MOD 11]) (hlo : 2 * a + 11 ≤ K)
    (hhi : K ≤ M + x) : ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ u + v = K := by
  by_contra h
  rw [Nat.two_mul] at hmod
  apply eleven_overlap (c := 1) hx hx hX hX ha ha hmod (by omega) ⟨hhi, hhi⟩
  intro u hu v hv he
  refine ⟨by decide, ?_⟩
  by_contra hne
  exact h ⟨u, hu, v, hv, hne, he⟩

end Erdos361.Reciprocal
