module

public import Erdos361.Exact.RampFiveUpper
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lower cutoff at a half-integral threshold modulo five

When n = 4u + 2, the four largest sites of label one through u + 8
are u + 8, u + 3, u - 2 and u - 7. They sum to n. Any four selected
sites in this range therefore leave a strictly positive deficit.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- At most one selected site occurs at each of the three positions
above u - 7. -/
private theorem ramp_five_more_sum {n : ℕ} {B : Finset ℕ} (hn : n = 4 * (n / 4) + 2)
    (hcard : B.card = 4) (hB : ∀ x ∈ B, 5 ∣ x + n ∧ x ≤ n / 4 + 8) :
    (∑ b ∈ B, b) ≤ n := by
  let u := n / 4
  have hterms (x : ℕ) (hx : x ∈ B) :
      x + 7 ≤ u + (if x = u - 2 then 5 else 0) + (if x = u + 3 then 10 else 0) +
        (if x = u + 8 then 15 else 0) := by
    obtain ⟨hdiv, htop⟩ := hB x hx
    unfold u
    split_ifs <;> omega
  have hbound := Finset.sum_le_sum hterms
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq', smul_eq_mul,
    hcard, u] at hbound
  split_ifs at hbound <;> omega

/-- Keeping three terms fixed turns each further term into a distinct
missing multiple of five. -/
private theorem ramp_five_more_low {n N : ℕ} {A E : Finset ℕ} (hn : n = 4 * (n / 4) + 2)
    (ha : Avoids A n) (he : E ⊆ A)
    (hE : ∀ x ∈ E, ¬ 5 ∣ x ∧ 5 ∣ x + n ∧ n ≤ 4 * x + N ∧ x ≤ n / 4 + 8) :
    E.card ≤ (multiplesInInterval N 5 \ A).card + 3 := by
  by_cases h3 : 3 ≤ E.card
  · obtain ⟨C, hC, hc⟩ := Finset.exists_subset_card_eq h3
    let f (x : ℕ) := n - (x + ∑ c ∈ C, c)
    have hmaps : Set.MapsTo f (E \ C : Finset ℕ) (multiplesInInterval N 5 \ A : Finset ℕ) := by
      intro x hx
      obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hx
      let B := insert x C
      have hb : B ⊆ E := Finset.insert_subset hmem hC
      have hcard : B.card = 4 := by rw [show B = insert x C from rfl,
        Finset.card_insert_of_notMem hnot, hc]
      have hlt := lt_of_le_of_ne
        (ramp_five_more_sum hn hcard fun y hy =>
          ⟨(hE y (hb hy)).2.1, (hE y (hb hy)).2.2.2⟩)
        (ha B (Finset.mem_powerset.mpr (hb.trans he)))
      have hlo := Finset.sum_le_sum (fun y hy => (hE y (hb hy)).2.2.1)
      rw [Finset.sum_const, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        smul_eq_mul, smul_eq_mul, hcard] at hlo
      have hsum : 5 ∣ ∑ y ∈ B, (y + n) := Finset.dvd_sum fun y hy => (hE y (hb hy)).2.1
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard] at hsum
      have hdef : f x = n - ∑ y ∈ B, y := by simp only [f, B, Finset.sum_insert hnot]
      have hdiv : 5 ∣ f x := by omega
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨f x / 5,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.mul_div_cancel' hdiv⟩, ?_⟩
      intro hy
      have hmiss : f x ∉ B := fun h => (hE _ (hb h)).1 hdiv
      apply ha (insert (f x) B)
        (Finset.mem_powerset.mpr (Finset.insert_subset hy (hb.trans he)))
      rw [Finset.sum_insert hmiss, hdef, Nat.sub_add_cancel hlt.le]
    have hinj : Set.InjOn f (E \ C : Finset ℕ) := by
      intro x hx y hy heq
      have hpos (z : ℕ) (hz : z ∈ E \ C) : 1 ≤ f z :=
        (Finset.mem_Icc.mp (multiplesInInterval_subset N (by decide : 0 < 5)
          (Finset.mem_sdiff.mp (hmaps hz)).1)).1
      have hxpos := hpos x hx
      have hypos := hpos y hy
      unfold f at heq hxpos hypos
      omega
    have hle := Finset.card_le_card_of_injOn f hmaps hinj
    rw [Finset.card_sdiff_of_subset hC] at hle
    omega
  · omega

/-- The half-integral threshold reduces the correction by one. -/
theorem ramp_five_more_upper {n N : ℕ} {A : Finset ℕ} (h6 : 6 ∣ n) (h4 : ¬ 4 ∣ n)
    (hl : n / 4 + 20 ≤ N) (hA : A ⊆ Finset.Icc 1 N) (ha : Avoids A n)
    (hclass : ∀ x ∈ A, 5 ∣ x ∨ (5 ∣ x + n ∧ n ≤ 4 * x + N)) :
    A.card ≤ N / 5 + ((N + n) / 5 - n / 4) + 1 := by
  have hn : n = 4 * (n / 4) + 2 := by omega
  let T := A.filter (fun x => ¬ 5 ∣ x)
  let E := T.filter (· ≤ n / 4 + 8)
  have hE : E.card ≤ (multiplesInInterval N 5 \ A).card + 3 := by
    apply ramp_five_more_low hn ha ((Finset.filter_subset _ T).trans (Finset.filter_subset _ A))
    intro x hx
    obtain ⟨hxT, htop⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxA, hx5⟩ := Finset.mem_filter.mp hxT
    obtain ⟨hdiv, hlo⟩ := (hclass x hxA).resolve_left hx5
    exact ⟨hx5, hdiv, hlo, htop⟩
  have hcount : A.card + (multiplesInInterval N 5 \ A).card ≤
      N / 5 + ((N + n) / 5 - (n / 4 + 8 + n) / 5) + E.card :=
    ramp_five_accounting_at (n / 4 + 8) hA fun x hx => (hclass x hx).imp_right And.left
  have hfloor : (n / 4 + 8 + n) / 5 = n / 4 + 2 := by omega
  omega

end Erdos361.Reciprocal
