module

public import Erdos361.Exact.FifthElevenAccounting
import Erdos361.Exact.FifthLowProgression
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The lower cutoff on the fifth band modulo eleven

Ten nonmultiples through n / 10 + 44 leave a positive deficit divisible
by eleven. Keeping nine fixed gives a distinct missing multiple for
each further term.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Reflect the terms about the endpoint of the low progression.
The ten distinct distances sum to at least 11 times 45. -/
private theorem fifth_eleven_sum {n : ℕ} {B : Finset ℕ} (hd : 420 ∣ n)
    (hcard : B.card = 10) (hB : ∀ x ∈ B, 11 ∣ x + n ∧ x ≤ n / 10 + 44) :
    (∑ x ∈ B, x) + 55 ≤ n := by
  let f (x : ℕ) := n / 10 + 44 - x
  have hinj : Set.InjOn f B := by
    intro x hx y hy he
    have hxhi := (hB x hx).2
    have hyhi := (hB y hy).2
    unfold f at he
    omega
  have hterms (y : ℕ) (hy : y ∈ B.image f) : ∃ i : ℕ, y = 0 + 11 * i := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hdiv, htop⟩ := hB x hx
    simp only [Nat.zero_add]
    change 11 ∣ f x
    unfold f
    omega
  have hbound := fifth_low_progression hterms 9
  rw [Finset.card_image_of_injOn hinj, hcard, Finset.sum_image hinj] at hbound
  have hsum : (∑ x ∈ B, x) + (∑ x ∈ B, f x) = 10 * (n / 10 + 44) := by
    rw [← Finset.sum_add_distrib]
    have heq (x : ℕ) (hx : x ∈ B) : x + f x = n / 10 + 44 :=
      Nat.add_sub_of_le (hB x hx).2
    rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, hcard]
  omega

/-- The lower bound on each term puts the deficit inside the prefix. -/
private theorem fifth_eleven_deficit {n N : ℕ} {A B : Finset ℕ} (hd : 420 ∣ n)
    (hl : n / 6 + 1000 ≤ N) (ha : Avoids A n) (hb : B ⊆ A) (hcard : B.card = 10)
    (hB : ∀ x ∈ B, ¬ 11 ∣ x ∧ 11 ∣ x + n ∧ 19 * n ≤ 200 * x ∧ x ≤ n / 10 + 44) :
    (∑ b ∈ B, b) < n ∧ n - (∑ b ∈ B, b) ∈ multiplesInInterval N 11 \ A := by
  have hbound := fifth_eleven_sum hd hcard fun x hx => ⟨(hB x hx).2.1, (hB x hx).2.2.2⟩
  have hlt : (∑ b ∈ B, b) < n := by omega
  have hlow := Finset.sum_le_sum (fun x hx => (hB x hx).2.2.1)
  rw [Finset.sum_const, ← Finset.mul_sum, smul_eq_mul, hcard] at hlow
  have hsum : 11 ∣ ∑ x ∈ B, (x + n) := Finset.dvd_sum fun x hx => (hB x hx).2.1
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard] at hsum
  let y := n - ∑ b ∈ B, b
  have hdiv : 11 ∣ y := by unfold y; omega
  refine ⟨hlt, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
  · refine Finset.mem_image.mpr ⟨y / 11, Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      Nat.mul_div_cancel' hdiv⟩ <;> unfold y at * <;> omega
  · intro hy
    have hnot : y ∉ B := fun h => (hB y h).1 hdiv
    apply ha (insert y B) (Finset.mem_powerset.mpr (Finset.insert_subset hy hb))
    rw [Finset.sum_insert hnot, Nat.sub_add_cancel hlt.le]

/-- Each term past the first nine gives a distinct hole. -/
private theorem fifth_eleven_low {n N : ℕ} {A E : Finset ℕ} (hd : 420 ∣ n)
    (hl : n / 6 + 1000 ≤ N) (ha : Avoids A n) (he : E ⊆ A)
    (hE : ∀ x ∈ E, ¬ 11 ∣ x ∧ 11 ∣ x + n ∧ 19 * n ≤ 200 * x ∧ x ≤ n / 10 + 44) :
    E.card ≤ (multiplesInInterval N 11 \ A).card + 9 := by
  by_cases h9 : 9 ≤ E.card
  · obtain ⟨C, hC, hc⟩ := Finset.exists_subset_card_eq h9
    have hstep (x : ℕ) (hx : x ∈ E \ C) :
        x + (∑ c ∈ C, c) < n ∧ n - (x + ∑ c ∈ C, c) ∈ multiplesInInterval N 11 \ A := by
      obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hx
      have hsub := Finset.insert_subset hmem hC
      have hcount : (insert x C).card = 10 := by
        rw [Finset.card_insert_of_notMem hnot, hc]
      simpa only [Finset.sum_insert hnot] using
        fifth_eleven_deficit hd hl ha (hsub.trans he) hcount (fun y hy => hE y (hsub hy))
    let f (x : ℕ) := n - (x + ∑ c ∈ C, c)
    have hmaps : Set.MapsTo f (E \ C : Finset ℕ) (multiplesInInterval N 11 \ A : Finset ℕ) :=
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

/-- Counting the tail above the fourth site past n / 10 leaves room
for five extra terms beyond the strict model. -/
theorem fifth_eleven_upper {n N : ℕ} {A : Finset ℕ} (hd : 420 ∣ n) (_hp : ¬ 11 ∣ n)
    (_hn : 100000000 ≤ n) (hl : n / 6 + 1000 ≤ N) (_hu : 5 * N + 1000 ≤ n)
    (hA : A ⊆ Finset.Icc 1 N) (ha : Avoids A n)
    (hclass : ∀ x ∈ A, 11 ∣ x ∨ (11 ∣ x + n ∧ 19 * n ≤ 200 * x ∧ N < 2 * x)) :
    A.card ≤ N / 11 + ((N + n) / 11 - n / 10) + 5 := by
  let T := A.filter (fun x => ¬ 11 ∣ x)
  let E := T.filter (· ≤ n / 10 + 44)
  have hE : E.card ≤ (multiplesInInterval N 11 \ A).card + 9 := by
    apply fifth_eleven_low hd hl ha ((Finset.filter_subset _ T).trans (Finset.filter_subset _ A))
    intro x hx
    obtain ⟨hxT, htop⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxA, hx11⟩ := Finset.mem_filter.mp hxT
    obtain ⟨hdiv, hlow, _⟩ := (hclass x hxA).resolve_left hx11
    exact ⟨hx11, hdiv, hlow, htop⟩
  have hcount : A.card + (multiplesInInterval N 11 \ A).card ≤
      N / 11 + ((N + n) / 11 - (n / 10 + 44 + n) / 11) + E.card :=
    fifth_eleven_accounting_at (n / 10 + 44) hA fun x hx => (hclass x hx).imp_right And.left
  have hfloor : (n / 10 + 44 + n) / 11 = n / 10 + 4 := by omega
  omega

end Erdos361.Reciprocal
