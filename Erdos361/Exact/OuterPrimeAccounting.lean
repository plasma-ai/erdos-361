module

public import Erdos361.Exact.OuterPrimeDefs

/-! # Counting the two residue classes by their progression indices -/

@[expose] public section

namespace Erdos361.Reciprocal.OuterPrime

theorem mem_multiples {p x N : ℕ} (hp : 0 < p)
    (hx : x ∈ Finset.Icc 1 N) (hdiv : p ∣ x) : x ∈ multiplesInInterval N p := by
  obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp hx
  exact Finset.mem_image.mpr ⟨x / p, Finset.mem_Icc.mpr
    ⟨Nat.div_pos (Nat.le_of_dvd hx1 hdiv) hp, Nat.div_le_div_right hxN⟩,
    Nat.mul_div_cancel' hdiv⟩

/-- Fit the tail of one progression into the interval of available indices. -/
theorem tail_card {p N v j : ℕ} {F : Finset ℕ}
    (hF : ∀ x ∈ F, x ≤ N ∧ p ∣ x + v ∧ p * j < x + v) :
    F.card ≤ (N + v) / p - j := by
  let f (x : ℕ) := (x + v) / p
  have he (x : ℕ) (hx : x ∈ F) : p * f x = x + v := Nat.mul_div_cancel' (hF x hx).2.1
  have hmaps : Set.MapsTo f F (Finset.Ioc j ((N + v) / p)) := by
    intro x hx
    have h := hF x hx
    refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right (Nat.add_le_add_right h.1 v)⟩
    exact Nat.lt_of_mul_lt_mul_left (h.2.2.trans_eq (he x hx).symm)
  have hi : Set.InjOn f F := by
    intro x hx y hy h
    apply Nat.add_right_cancel (m := v)
    rw [← he x hx, ← he y hy, h]
  simpa only [Nat.card_Ioc] using Finset.card_le_card_of_injOn f hmaps hi

variable {p n N t m a : ℕ} {A : Finset ℕ} (D : Data p n N t m a)
include D

/-- Count the exceptional terms through the chosen index j separately. -/
theorem accounting (j : ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (hclass : ∀ x ∈ A, ¬ p ∣ x → p ∣ x + n) :
    A.card + (multiplesInInterval N p \ A).card ≤ N / p + ((N + n) / p - j) +
      ((A.filter (fun x => ¬ p ∣ x)).filter (fun x => x + n ≤ p * j)).card := by
  let T := A.filter (fun x => ¬ p ∣ x)
  let E := T.filter (fun x => x + n ≤ p * j)
  let F := T.filter (fun x => ¬ x + n ≤ p * j)
  have hF : F.card ≤ (N + n) / p - j := by
    apply tail_card
    intro x hx
    obtain ⟨hxT, htop⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxA, hxnd⟩ := Finset.mem_filter.mp hxT
    exact ⟨(Finset.mem_Icc.mp (hA hxA)).2, hclass x hxA hxnd, not_le.mp htop⟩
  have hm : A.filter (fun x => p ∣ x) ⊆ multiplesInInterval N p ∩ A := by
    intro x hx
    obtain ⟨hxA, hdiv⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_inter.mpr ⟨mem_multiples D.prime.pos (hA hxA) hdiv, hxA⟩
  have hmul := Finset.card_le_card hm
  have hholes := Finset.card_sdiff_add_card_inter (multiplesInInterval N p) A
  rw [multiplesInInterval_card N D.prime.pos] at hholes
  have hsplit : (A.filter (fun x => p ∣ x)).card + T.card = A.card :=
    A.card_filter_add_card_filter_not (fun x => p ∣ x)
  have hsplit' : E.card + F.card = T.card :=
    T.card_filter_add_card_filter_not (fun x => x + n ≤ p * j)
  change A.card + _ ≤ _ + E.card
  omega

/-- A pair of half-label sums has a deficit divisible by p. -/
theorem deficit_dvd {z : ℕ} (hd : p ∣ z + 2 * t * n) : p ∣ n - z := by
  have he : n - z = p * n - (z + 2 * t * n) := by
    rw [D.odd, Nat.succ_mul]
    omega
  rw [he]
  exact Nat.dvd_sub (dvd_mul_right _ _) hd

end Erdos361.Reciprocal.OuterPrime
