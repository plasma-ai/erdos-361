module

public import Erdos361.Exact.SevenAccounting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The lower cutoff on the ramp modulo seven

Six nonmultiples through n / 6 + 14 leave a positive deficit divisible
by seven. Holding five of them fixed gives a different missing multiple
for each further term.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Only the three sites n / 6, n / 6 + 7 and n / 6 + 14 can exceed
n / 6 - 7. Together they contribute at most 42 above that bound. -/
private theorem seven_deficit {n N : ℕ} {A B : Finset ℕ} (h60 : 60 ∣ n)
    (hlo : 20 * n ≤ 100 * N) (ha : Avoids A n) (hb : B ⊆ A) (hcard : B.card = 6)
    (hB : ∀ x ∈ B, ¬ 7 ∣ x ∧ 7 ∣ x + n ∧ 4 * n ≤ 25 * x ∧ x ≤ n / 6 + 14) :
    (∑ b ∈ B, b) < n ∧ n - (∑ b ∈ B, b) ∈ multiplesInInterval N 7 \ A := by
  have hterms (x : ℕ) (hx : x ∈ B) :
      x + 7 ≤ n / 6 + (if x = n / 6 then 7 else 0) + (if x = n / 6 + 7 then 14 else 0) +
        (if x = n / 6 + 14 then 21 else 0) := by
    obtain ⟨_, hdiv, _, htop⟩ := hB x hx
    split_ifs <;> omega
  have hbound := Finset.sum_le_sum hterms
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq', smul_eq_mul,
    hcard] at hbound
  have hle : (∑ b ∈ B, b) ≤ n := by split_ifs at hbound <;> omega
  have hlt := lt_of_le_of_ne hle (ha B (Finset.mem_powerset.mpr hb))
  have hlow := Finset.sum_le_sum (fun x hx => (hB x hx).2.2.1)
  rw [Finset.sum_const, ← Finset.mul_sum, smul_eq_mul, hcard] at hlow
  have hsum : 7 ∣ ∑ x ∈ B, (x + n) := Finset.dvd_sum fun x hx => (hB x hx).2.1
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard] at hsum
  let y := n - ∑ b ∈ B, b
  have hdiv : 7 ∣ y := by unfold y; omega
  refine ⟨hlt, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
  · refine Finset.mem_image.mpr ⟨y / 7, Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      Nat.mul_div_cancel' hdiv⟩ <;> unfold y at * <;> omega
  · intro hy
    have hnot : y ∉ B := fun h => (hB y h).1 hdiv
    apply ha (insert y B) (Finset.mem_powerset.mpr (Finset.insert_subset hy hb))
    rw [Finset.sum_insert hnot, Nat.sub_add_cancel hle]

/-- Each term past the first five gives a distinct hole. -/
private theorem seven_low {n N : ℕ} {A E : Finset ℕ} (h60 : 60 ∣ n)
    (hlo : 20 * n ≤ 100 * N) (ha : Avoids A n) (he : E ⊆ A)
    (hE : ∀ x ∈ E, ¬ 7 ∣ x ∧ 7 ∣ x + n ∧ 4 * n ≤ 25 * x ∧ x ≤ n / 6 + 14) :
    E.card ≤ (multiplesInInterval N 7 \ A).card + 5 := by
  by_cases h5 : 5 ≤ E.card
  · obtain ⟨C, hC, hc⟩ := Finset.exists_subset_card_eq h5
    have hstep (x : ℕ) (hx : x ∈ E \ C) :
        x + (∑ c ∈ C, c) < n ∧ n - (x + ∑ c ∈ C, c) ∈ multiplesInInterval N 7 \ A := by
      obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hx
      have hsub := Finset.insert_subset hmem hC
      have hcount : (insert x C).card = 6 := by
        rw [Finset.card_insert_of_notMem hnot, hc]
      simpa only [Finset.sum_insert hnot] using
        seven_deficit h60 hlo ha (hsub.trans he) hcount (fun y hy => hE y (hsub hy))
    let f (x : ℕ) := n - (x + ∑ c ∈ C, c)
    have hmaps : Set.MapsTo f (E \ C : Finset ℕ) (multiplesInInterval N 7 \ A : Finset ℕ) :=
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

/-- Counting the tail above the second site past n / 6 leaves room
for three extra terms beyond the strict model. -/
theorem third_join_seven_upper {n N : ℕ} {A : Finset ℕ} (h60 : 60 ∣ n) (_h7 : ¬ 7 ∣ n)
    (hlo : 20 * n ≤ 100 * N) (_hhi : 100 * N ≤ 32 * n) (hn : 100000 ≤ n)
    (hA : A ⊆ Finset.Icc 1 N) (ha : Avoids A n)
    (hclass : ∀ x ∈ A, 7 ∣ x ∨ (7 ∣ x + n ∧ 4 * n ≤ 25 * x)) :
    A.card ≤ N / 7 + ((N + n) / 7 - n / 6) + 3 := by
  let T := A.filter (fun x => ¬ 7 ∣ x)
  let E := T.filter (· ≤ n / 6 + 14)
  have hE : E.card ≤ (multiplesInInterval N 7 \ A).card + 5 := by
    apply seven_low h60 hlo ha ((Finset.filter_subset _ T).trans (Finset.filter_subset _ A))
    intro x hx
    obtain ⟨hxT, htop⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxA, hx7⟩ := Finset.mem_filter.mp hxT
    obtain ⟨hdiv, hlow⟩ := (hclass x hxA).resolve_left hx7
    exact ⟨hx7, hdiv, hlow, htop⟩
  have hcount : A.card + (multiplesInInterval N 7 \ A).card ≤
      N / 7 + ((N + n) / 7 - (n / 6 + 14 + n) / 7) + E.card :=
    seven_accounting_at (n / 6 + 14) hA fun x hx => (hclass x hx).imp_right And.left
  have hfloor : (n / 6 + 14 + n) / 7 = n / 6 + 2 := by omega
  omega

/-- The strict ramp bound below the join. -/
theorem seven_upper {n N : ℕ} {A : Finset ℕ} (h60 : 60 ∣ n) (_h7 : ¬ 7 ∣ n)
    (hlo : 20 * n ≤ 100 * N) (_hhi : 100 * N ≤ 31 * n) (hn : 100000 ≤ n)
    (hA : A ⊆ Finset.Icc 1 N) (ha : Avoids A n)
    (hclass : ∀ x ∈ A, 7 ∣ x ∨ (7 ∣ x + n ∧ 4 * n ≤ 25 * x)) :
    A.card ≤ N / 7 + ((N + n) / 7 - n / 6) + 3 :=
  third_join_seven_upper h60 _h7 hlo (by omega) hn hA ha hclass

end Erdos361.Reciprocal
