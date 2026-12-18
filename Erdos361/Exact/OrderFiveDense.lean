module

public import Erdos361.Exact.RampFivePast
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Recovering the order-five class from the multiples alone

Any single term or pair in the target class leaves enough room to
complete the sum with distinct multiples of five. Thus at most one
term has label two and labels one and three cannot coexist. A large
prefix then has enough nonmultiples near the quarter to test every
exceptional term.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem order_five_tail {C : Finset ℕ} {n N T : ℕ} (h5 : ¬ 5 ∣ n)
    (hC : ∀ x ∈ C, x ≤ N ∧ ¬ 5 ∣ x)
    (hhit : ∀ B ⊆ C, B.card ≤ 2 → ¬ 5 ∣ (∑ b ∈ B, b) + 4 * n) :
    C.card ≤ (C.filter (· ≤ T)).card + (N / 5 + 1 - T / 5) + 1 := by
  have hlabel (x : ℕ) (hx : x ∈ C) : 5 ∣ x + n ∨ 5 ∣ x + 2 * n ∨ 5 ∣ x + 3 * n := by
    have h := hhit {x} (singleton_subset_iff.mpr hx) (by simp)
    rw [sum_singleton] at h
    simpa only [one_mul, h, or_false] using ramp_five_label h5 (hC x hx).2
  have hpair (x y : ℕ) (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
      ¬ 5 ∣ x + y + 4 * n := by
    have h := hhit {x, y} (insert_subset hx (singleton_subset_iff.mpr hy)) (by simp [hne])
    simpa [hne] using h
  let D := C.filter (fun x => ¬ x ≤ T)
  let E := D.filter (fun x => 5 ∣ x + 2 * n)
  have hE : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx, hx2⟩ := mem_filter.mp hx
    obtain ⟨hy, hy2⟩ := mem_filter.mp hy
    by_contra hne
    exact hpair x y (mem_filter.mp hx).1 (mem_filter.mp hy).1 hne (by omega)
  let F := D.filter (fun x => ¬ 5 ∣ x + 2 * n)
  have hmaps : Set.MapsTo (fun x => x / 5) F (Icc (T / 5) (N / 5)) := by
    intro x hx
    obtain ⟨hc, ht⟩ := mem_filter.mp (mem_filter.mp hx).1
    exact mem_Icc.mpr ⟨Nat.div_le_div_right (le_of_not_ge ht),
      Nat.div_le_div_right (hC x hc).1⟩
  have hinj : Set.InjOn (fun x => x / 5) F := by
    intro x hx y hy he
    change x / 5 = y / 5 at he
    obtain ⟨hx, hx2⟩ := mem_filter.mp hx
    obtain ⟨hy, hy2⟩ := mem_filter.mp hy
    have hxC := (mem_filter.mp hx).1
    have hyC := (mem_filter.mp hy).1
    by_contra hne
    have hp := hpair x y hxC hyC hne
    rcases hlabel x hxC with h | h | h <;> rcases hlabel y hyC with h' | h' | h' <;> omega
  have hf : F.card ≤ (Icc (T / 5) (N / 5)).card := card_le_card_of_injOn _ hmaps hinj
  rw [Nat.card_Icc] at hf
  have ht : (C.filter (· ≤ T)).card + D.card = C.card :=
    C.card_filter_add_card_filter_not (· ≤ T)
  have he : E.card + F.card = D.card := D.card_filter_add_card_filter_not (fun x => 5 ∣ x + 2 * n)
  omega

/-- Competitive cardinality and few missing multiples force the
class and separation conditions for the two upper bounds. -/
theorem order_five_dense {n N : ℕ} {A : Finset ℕ} (h5 : ¬ 5 ∣ n)
    (hl : n / 3 ≤ N) (hu : 55 * N ≤ 26 * n) (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hsize : N / 5 + ((N + n) / 5 - n / 4) ≤ A.card + 1)
    (hholes : 5000 * ((multiplesInInterval N 5 \ A).card + 10) ≤ N) :
    ∀ x ∈ A, 5 ∣ x ∨ (5 ∣ x + n ∧ n ≤ 4 * x + N ∧ N < 2 * x + 1) := by
  let C := A \ multiplesInInterval N 5
  let T := (32 * n + n / 3) / 128
  let E := C.filter (· ≤ T)
  have hC (x : ℕ) (hx : x ∈ C) : x ≤ N ∧ ¬ 5 ∣ x := by
    obtain ⟨hm, hnot⟩ := mem_sdiff.mp hx
    obtain ⟨hpos, hle⟩ := mem_Icc.mp (hA hm)
    refine ⟨hle, fun h => hnot ?_⟩
    exact mem_image.mpr ⟨x / 5, mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hpos h) (by decide), Nat.div_le_div_right hle⟩,
      Nat.mul_div_cancel' h⟩
  have hhit (B : Finset ℕ) (hB : B ⊆ C) (hs : ∑ b ∈ B, b ≤ 2 * N) :
      ¬ 5 ∣ (∑ b ∈ B, b) + 4 * n := by
    intro hm
    apply forbid_deficit_of_multiples (k := 5) (by decide) ha hB <;> omega
  have htail : C.card ≤ E.card + (N / 5 + 1 - T / 5) + 1 := by
    apply order_five_tail h5 hC
    intro B hB hcard
    apply hhit B hB
    apply le_trans _ (Nat.mul_le_mul_right N hcard)
    simpa only [smul_eq_mul] using sum_le_card_nsmul B (fun b => b) N
      (fun b hb => (hC b (hB hb)).1)
  have he : 5 ≤ E.card := by
    have h : A.card ≤ C.card + (multiplesInInterval N 5).card := card_le_card_sdiff_add_card
    rw [multiplesInInterval_card N (by decide)] at h
    unfold T at htail
    omega
  have hlabel : ∀ x ∈ E, 5 ∣ x + n := by
    apply ramp_five_labels h5 (fun x hx => (hC x (mem_filter.mp hx).1).2) he
    intro B hB hcard
    have hs : ∑ b ∈ B, b ≤ 3 * T := by
      apply le_trans _ (Nat.mul_le_mul_right T hcard)
      simpa only [smul_eq_mul] using sum_le_card_nsmul B (fun b => b) T
        (fun _ hb => (mem_filter.mp (hB hb)).2)
    intro hm
    apply forbid_deficit_of_multiples (k := 5) (by decide) ha
      (hB.trans (filter_subset _ C)) <;> unfold T at hs <;> omega
  apply ramp_five_past_of_near h5 hl hu hA ha hholes
  refine le_trans (show 4 ≤ E.card by omega) (card_le_card ?_)
  intro x hx
  obtain ⟨hc, ht⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨(mem_sdiff.mp hc).1, hlabel x hx, by unfold T at ht; omega⟩

end Erdos361.Reciprocal
