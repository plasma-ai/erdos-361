module

public import Erdos361.Reciprocal.Definitions

/-!
# Complementary pairs above the prefix

Each occupied pair contributes at most one term. Counting the empty
pairs as well makes the bound useful for forcing a residue class.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Count both the occupied and empty pairs above N. For even targets
the pair at the midpoint consists of a single term. -/
theorem outer_pairs {A : Finset ℕ} {n N : ℕ} (hN : 2 * N + 1 ≤ n)
    (hA : A ⊆ Finset.Icc 1 (n - N - 1)) (ha : Avoids A n) :
    A.card + ((Finset.Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)).card ≤
      (A ∩ Finset.Icc 1 N).card + (n / 2 - N) := by
  let T := A \ Finset.Icc 1 N
  let P := Finset.Ioc N (n / 2)
  let slot (x : ℕ) := min x (n - x)
  have htop (x : ℕ) (hx : x ∈ T) : N < x ∧ x ≤ n - N - 1 := by
    obtain ⟨hxA, hxN⟩ := Finset.mem_sdiff.mp hx
    have := Finset.mem_Icc.mp (hA hxA)
    rw [Finset.mem_Icc] at hxN
    omega
  have hmaps : Set.MapsTo slot T (P.filter (fun y => ¬ (y ∉ A ∧ n - y ∉ A))) := by
    intro x hx
    have := htop x hx
    have hxA := (Finset.mem_sdiff.mp hx).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ?_, ?_⟩
    · dsimp [slot]
      omega
    · rintro ⟨hl, hr⟩
      rcases le_total x (n - x) with h | h
      · exact hl (by simpa only [slot, min_eq_left h] using hxA)
      · exact hr (by simpa only [slot, min_eq_right h, Nat.sub_sub_self (show x ≤ n by omega)]
          using hxA)
  have hinj : (T : Set ℕ).InjOn slot := by
    intro x hx y hy heq
    by_contra hne
    have hxy := htop x hx
    have hyv := htop y hy
    apply ha {x, y} (Finset.mem_powerset.mpr (Finset.insert_subset
      (Finset.mem_sdiff.mp hx).1 (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hy).1)))
    rw [Finset.sum_pair hne]
    dsimp [slot] at heq
    omega
  have hbound := Finset.card_le_card_of_injOn slot hmaps hinj
  have hpairs := P.card_filter_add_card_filter_not (fun y => y ∉ A ∧ n - y ∉ A)
  have hcount : T.card + (A ∩ Finset.Icc 1 N).card = A.card :=
    Finset.card_sdiff_add_card_inter _ _
  have hP : P.card = n / 2 - N := Nat.card_Ioc _ _
  unfold P at hpairs hbound hP
  omega

end Erdos361.Reciprocal
