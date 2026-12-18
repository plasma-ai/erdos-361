module

public import Erdos361.Reciprocal.Lower
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# An upper bound for the prime ramp modulo five

Four nonmultiples through n / 4 + 5 leave a positive deficit divisible
by five. Keeping three terms fixed charges every further such term to
a different missing multiple.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A deficit lies inside the prefix if none of the four terms is
more than N / 4 below the threshold. -/
private theorem ramp_five_deficit {n N : ℕ} {A B : Finset ℕ} (h12 : 12 ∣ n)
    (ha : Avoids A n) (hb : B ⊆ A) (hcard : B.card = 4)
    (hB : ∀ x ∈ B, ¬ 5 ∣ x ∧ 5 ∣ x + n ∧ 4 * (n / 4) ≤ 4 * x + N ∧ x ≤ n / 4 + 5) :
    (∑ b ∈ B, b) < n ∧ n - (∑ b ∈ B, b) ∈ multiplesInInterval N 5 \ A := by
  have hterms (x : ℕ) (hx : x ∈ B) :
      x + 5 ≤ n / 4 + (if x = n / 4 then 5 else 0) + (if x = n / 4 + 5 then 10 else 0) := by
    obtain ⟨_, hdiv, _, htop⟩ := hB x hx
    split_ifs <;> omega
  have hbound := Finset.sum_le_sum hterms
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.sum_ite_eq', Finset.sum_ite_eq', smul_eq_mul, smul_eq_mul,
    hcard] at hbound
  have hlt : (∑ b ∈ B, b) < n := by split_ifs at hbound <;> omega
  have hlo := Finset.sum_le_sum (fun x hx => (hB x hx).2.2.1)
  rw [Finset.sum_const, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    smul_eq_mul, smul_eq_mul, hcard] at hlo
  have hsum : 5 ∣ ∑ x ∈ B, (x + n) := Finset.dvd_sum fun x hx => (hB x hx).2.1
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard] at hsum
  let y := n - ∑ b ∈ B, b
  have hdiv : 5 ∣ y := by unfold y; omega
  refine ⟨hlt, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
  · refine Finset.mem_image.mpr ⟨y / 5, Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      Nat.mul_div_cancel' hdiv⟩ <;> unfold y at * <;> omega
  · intro hy
    have hnot : y ∉ B := fun h => (hB y h).1 hdiv
    apply ha (insert y B) (Finset.mem_powerset.mpr (Finset.insert_subset hy hb))
    rw [Finset.sum_insert hnot, Nat.sub_add_cancel hlt.le]

/-- Each term past the first three gives a distinct hole. -/
private theorem ramp_five_low {n N : ℕ} {A E : Finset ℕ} (h12 : 12 ∣ n)
    (ha : Avoids A n) (he : E ⊆ A)
    (hE : ∀ x ∈ E, ¬ 5 ∣ x ∧ 5 ∣ x + n ∧ 4 * (n / 4) ≤ 4 * x + N ∧ x ≤ n / 4 + 5) :
    E.card ≤ (multiplesInInterval N 5 \ A).card + 3 := by
  by_cases h3 : 3 ≤ E.card
  · obtain ⟨C, hC, hc⟩ := Finset.exists_subset_card_eq h3
    have hstep (x : ℕ) (hx : x ∈ E \ C) :
        x + (∑ c ∈ C, c) < n ∧ n - (x + ∑ c ∈ C, c) ∈ multiplesInInterval N 5 \ A := by
      obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hx
      have hsub := Finset.insert_subset hmem hC
      have hcount : (insert x C).card = 4 := by
        rw [Finset.card_insert_of_notMem hnot, hc]
      simpa only [Finset.sum_insert hnot] using
        ramp_five_deficit h12 ha (hsub.trans he) hcount (fun y hy => hE y (hsub hy))
    let f (x : ℕ) := n - (x + ∑ c ∈ C, c)
    have hmaps : Set.MapsTo f (E \ C : Finset ℕ) (multiplesInInterval N 5 \ A : Finset ℕ) :=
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

/-- Bound the terms above an arbitrary cutoff in the nonzero class
by mapping them to their indices in the progression. -/
theorem ramp_five_accounting_at {n N : ℕ} {A : Finset ℕ} (t : ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hclass : ∀ x ∈ A, 5 ∣ x ∨ 5 ∣ x + n) :
    A.card + (multiplesInInterval N 5 \ A).card ≤ N / 5 + ((N + n) / 5 - (t + n) / 5) +
      ((A.filter (fun x => ¬ 5 ∣ x)).filter (· ≤ t)).card := by
  let T := A.filter (fun x => ¬ 5 ∣ x)
  let E := T.filter (· ≤ t)
  let F := T.filter (fun x => ¬ x ≤ t)
  have hF : F.card ≤ (N + n) / 5 - ((t + n) / 5) := by
    let f (x : ℕ) := (x + n) / 5
    have hmaps : Set.MapsTo f F (Finset.Ioc ((t + n) / 5) ((N + n) / 5)) := by
      intro x hx
      obtain ⟨hxT, htop⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxA, hx5⟩ := Finset.mem_filter.mp hxT
      have hdiv := (hclass x hxA).resolve_left hx5
      have hxN := (Finset.mem_Icc.mp (hA hxA)).2
      apply Finset.mem_Ioc.mpr
      unfold f
      omega
    have hinj : Set.InjOn f F := by
      intro x hx y hy heq
      have hdiv (z : ℕ) (hz : z ∈ F) : 5 ∣ z + n := by
        obtain ⟨hzA, hz5⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hz).1
        exact (hclass z hzA).resolve_left hz5
      have hx5 := hdiv x hx
      have hy5 := hdiv y hy
      unfold f at heq
      omega
    simpa only [Nat.card_Ioc] using Finset.card_le_card_of_injOn f hmaps hinj
  have hm : A.filter (fun x => 5 ∣ x) ⊆ multiplesInInterval N 5 ∩ A := by
    intro x hx
    obtain ⟨hxA, hdiv⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp (hA hxA)
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨x / 5, Finset.mem_Icc.mpr
      ⟨by omega, by omega⟩, Nat.mul_div_cancel' hdiv⟩, hxA⟩
  have hmul := Finset.card_le_card hm
  have hholes := Finset.card_sdiff_add_card_inter (multiplesInInterval N 5) A
  rw [multiplesInInterval_card N (by decide)] at hholes
  have hsplit : (A.filter (fun x => 5 ∣ x)).card + T.card = A.card :=
    A.card_filter_add_card_filter_not (fun x => 5 ∣ x)
  have hsplit' : E.card + F.card = T.card := T.card_filter_add_card_filter_not (· ≤ t)
  change A.card + _ ≤ _ + E.card
  omega

/-- Count multiples and the terms strictly above a given site of the
nonzero progression. The low terms are bounded separately. -/
theorem ramp_five_accounting {n N : ℕ} {A : Finset ℕ} (m : ℕ) (h12 : 12 ∣ n)
    (hA : A ⊆ Finset.Icc 1 N)
    (hclass : ∀ x ∈ A, 5 ∣ x ∨ (5 ∣ x + n ∧ 4 * (n / 4) ≤ 4 * x + N)) :
    A.card + (multiplesInInterval N 5 \ A).card ≤ N / 5 + ((N + n) / 5 - (n / 4 + m)) +
      ((A.filter (fun x => ¬ 5 ∣ x)).filter (· ≤ n / 4 + 5 * m)).card := by
  have h := ramp_five_accounting_at (n := n) (n / 4 + 5 * m) hA fun x hx =>
    (hclass x hx).imp_right And.left
  rwa [show (n / 4 + 5 * m + n) / 5 = n / 4 + m by omega] at h

/-- The two-class upper bound once the nonmultiples occupy the required
class and none lies too far below n / 4. -/
theorem ramp_five_upper {n N : ℕ} {A : Finset ℕ} (h12 : 12 ∣ n)
    (hl : n / 4 + 20 ≤ N) (hA : A ⊆ Finset.Icc 1 N) (ha : Avoids A n)
    (hclass : ∀ x ∈ A, 5 ∣ x ∨ (5 ∣ x + n ∧ 4 * (n / 4) ≤ 4 * x + N)) :
    A.card ≤ N / 5 + ((N + n) / 5 - n / 4) + 2 := by
  let T := A.filter (fun x => ¬ 5 ∣ x)
  let E := T.filter (· ≤ n / 4 + 5)
  have hE : E.card ≤ (multiplesInInterval N 5 \ A).card + 3 := by
    apply ramp_five_low h12 ha ((Finset.filter_subset _ T).trans (Finset.filter_subset _ A))
    intro x hx
    obtain ⟨hxT, htop⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxA, hx5⟩ := Finset.mem_filter.mp hxT
    obtain ⟨hdiv, hlo⟩ := (hclass x hxA).resolve_left hx5
    exact ⟨hx5, hdiv, hlo, htop⟩
  have hcount : A.card + (multiplesInInterval N 5 \ A).card ≤
      N / 5 + ((N + n) / 5 - (n / 4 + 1)) + E.card :=
    ramp_five_accounting 1 h12 hA hclass
  omega

end Erdos361.Reciprocal
