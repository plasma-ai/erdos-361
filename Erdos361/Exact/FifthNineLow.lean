module

public import Erdos361.Exact.FifthNineAccounting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The lower cutoff at the tie modulo nine

Six low terms of residue u sum to the target residue. Fixing five
of them sends every further term to a different missing multiple.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem fifth_nine_low_sum {u : ℕ} {B : Finset ℕ}
    (hB : ∀ x ∈ B, x ≡ u [MOD 9]) : (∑ x ∈ B, x) ≡ B.card * u [MOD 9] := by
  induction B using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert y B hy ih =>
    rw [Finset.sum_insert hy, Finset.card_insert_of_notMem hy, Nat.succ_mul, Nat.add_comm _ u]
    exact (hB y (Finset.mem_insert_self _ _)).add
      (ih fun z hz => hB z (Finset.mem_insert_of_mem hz))

/-- Each term lies between 4n / 25 and n / 6, so the deficit is
at most n / 25. Avoidance makes it strictly positive. -/
private theorem fifth_nine_deficit {n N u : ℕ} {A B : Finset ℕ}
    (hl : n ≤ 25 * N) (hu : n ≡ 6 * u [MOD 9]) (ha : Avoids A n)
    (hb : B ⊆ A) (hcard : B.card = 6)
    (hB : ∀ x ∈ B, ¬ 9 ∣ x ∧ x ≡ u [MOD 9] ∧ 4 * n ≤ 25 * x ∧ x ≤ n / 6) :
    (∑ b ∈ B, b) < n ∧ n - (∑ b ∈ B, b) ∈ multiplesInInterval N 9 \ A := by
  have htop := Finset.sum_le_sum fun x hx => (hB x hx).2.2.2
  rw [Finset.sum_const, smul_eq_mul, hcard] at htop
  have hle : (∑ b ∈ B, b) ≤ n := by omega
  have hlt := lt_of_le_of_ne hle (ha B (Finset.mem_powerset.mpr hb))
  have hlow := Finset.sum_le_sum (fun x hx => (hB x hx).2.2.1)
  rw [Finset.sum_const, ← Finset.mul_sum, smul_eq_mul, hcard] at hlow
  have hsum := fifth_nine_low_sum (B := B) fun x hx => (hB x hx).2.1
  rw [hcard] at hsum
  let y := n - ∑ b ∈ B, b
  have hdiv : 9 ∣ y := (Nat.modEq_iff_dvd' hle).mp (hsum.trans hu.symm)
  refine ⟨hlt, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
  · refine Finset.mem_image.mpr ⟨y / 9, Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      Nat.mul_div_cancel' hdiv⟩ <;> unfold y at * <;> omega
  · intro hy
    have hnot : y ∉ B := fun h => (hB y h).1 hdiv
    apply ha (insert y B) (Finset.mem_powerset.mpr (Finset.insert_subset hy hb))
    rw [Finset.sum_insert hnot, Nat.sub_add_cancel hle]

/-- Charge each low term after the first five to its deficit. -/
private theorem fifth_nine_holes {n N u : ℕ} {A E : Finset ℕ}
    (hl : n ≤ 25 * N) (hu : n ≡ 6 * u [MOD 9]) (ha : Avoids A n) (he : E ⊆ A)
    (hE : ∀ x ∈ E, ¬ 9 ∣ x ∧ x ≡ u [MOD 9] ∧ 4 * n ≤ 25 * x ∧ x ≤ n / 6) :
    E.card ≤ (multiplesInInterval N 9 \ A).card + 5 := by
  by_cases h5 : 5 ≤ E.card
  · obtain ⟨C, hC, hc⟩ := Finset.exists_subset_card_eq h5
    have hstep (x : ℕ) (hx : x ∈ E \ C) :
        x + (∑ c ∈ C, c) < n ∧ n - (x + ∑ c ∈ C, c) ∈ multiplesInInterval N 9 \ A := by
      obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hx
      have hsub := Finset.insert_subset hmem hC
      have hcount : (insert x C).card = 6 := by
        rw [Finset.card_insert_of_notMem hnot, hc]
      simpa only [Finset.sum_insert hnot] using
        fifth_nine_deficit hl hu ha (hsub.trans he) hcount (fun y hy => hE y (hsub hy))
    let f (x : ℕ) := n - (x + ∑ c ∈ C, c)
    have hmaps : Set.MapsTo f (E \ C : Finset ℕ) (multiplesInInterval N 9 \ A : Finset ℕ) :=
      fun x hx => (hstep x hx).2
    have hinj : Set.InjOn f (E \ C : Finset ℕ) := by
      intro x hx y hy heq
      have hxlt := (hstep x hx).1
      have hylt := (hstep y hy).1
      dsimp [f] at heq
      omega
    have hle := Finset.card_le_card_of_injOn f hmaps hinj
    rw [Finset.card_sdiff_of_subset hC] at hle
    omega
  · omega

/-- After discarding exceptional labels, at most five sites beyond
the model count can remain for either rounding at the join. -/
theorem fifth_nine_low {n N u : ℕ} {A : Finset ℕ} (hd : 420 ∣ n) (_h9 : ¬ 9 ∣ n)
    (_hn : 100000000 ≤ n) (hN : N = 8 * (n / 42) ∨ N = 8 * (n / 42) - 1)
    (hu : n ≡ 6 * u [MOD 9]) (hA : A ⊆ Finset.Icc 1 N) (ha : Avoids A n)
    (hclass : ∀ x ∈ A, 9 ∣ x ∨ (x ≡ u [MOD 9] ∧ 4 * n ≤ 25 * x)) :
    A.card ≤ n / 42 + 5 := by
  let E := A.filter (fun x => ¬ 9 ∣ x ∧ x ≤ n / 6)
  have hE : E.card ≤ (multiplesInInterval N 9 \ A).card + 5 := by
    apply fifth_nine_holes (by omega) hu ha (Finset.filter_subset _ A)
    intro x hx
    obtain ⟨hxA, hx9, htop⟩ := Finset.mem_filter.mp hx
    obtain ⟨hmod, hlow⟩ := (hclass x hxA).resolve_left hx9
    exact ⟨hx9, hmod, hlow, htop⟩
  have hcount : A.card + (multiplesInInterval N 9 \ A).card ≤ n / 42 + E.card :=
    fifth_nine_accounting hA hN hd fun x hx => (hclass x hx).imp_right And.left
  omega

/-- Removing the two exceptional labels costs at most three terms. -/
theorem fifth_nine_trim {n N u : ℕ} {A : Finset ℕ} (hd : 420 ∣ n) (h9 : ¬ 9 ∣ n)
    (hn : 100000000 ≤ n) (hN : N = 8 * (n / 42) ∨ N = 8 * (n / 42) - 1)
    (hu : n ≡ 6 * u [MOD 9]) (ha : Avoids A n)
    (hfew : ((A ∩ Finset.Icc 1 (n / 4)).filter
      fun x => x ≡ 7 * u [MOD 9] ∨ x ≡ 8 * u [MOD 9]).card ≤ 3)
    (hc : ∀ x ∈ A ∩ Finset.Icc 1 N, 9 ∣ x ∨ (x ≡ u [MOD 9] ∧ 4 * n ≤ 25 * x) ∨
      x ≡ 7 * u [MOD 9] ∨ x ≡ 8 * u [MOD 9]) :
    (A ∩ Finset.Icc 1 N).card ≤ n / 42 + 8 := by
  let C := A ∩ Finset.Icc 1 N
  let T := (A ∩ Finset.Icc 1 (n / 4)).filter fun x => x ≡ 7 * u [MOD 9] ∨ x ≡ 8 * u [MOD 9]
  have hbound : (C \ T).card ≤ n / 42 + 5 := by
    apply fifth_nine_low hd h9 hn hN hu (Finset.sdiff_subset.trans Finset.inter_subset_right)
    · intro B hB
      exact ha B (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hB).trans
        (Finset.sdiff_subset.trans Finset.inter_subset_left)))
    · intro x hx
      obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hx
      refine (hc x hmem).imp_right fun h => h.resolve_right fun he => hnot ?_
      obtain ⟨hxA, hxN⟩ := Finset.mem_inter.mp hmem
      have hx4 := Finset.Icc_subset_Icc_right (show N ≤ n / 4 by omega) hxN
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hxA, hx4⟩, he⟩
  have hle : C.card ≤ (C \ T).card + T.card := Finset.card_le_card_sdiff_add_card
  change T.card ≤ 3 at hfew
  change C.card ≤ _
  omega

end Erdos361.Reciprocal
