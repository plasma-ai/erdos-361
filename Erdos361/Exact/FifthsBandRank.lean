module

public import Erdos361.Exact.TenSplit
import Erdos361.Exact.TenHighLeftRank
import all Erdos361.Exact.TenRank
import all Erdos361.Exact.Prefix
import Erdos361.Exact.RestrictedSum

/-!
# Ranks on the two bands at two fifths

Write n = 5V = 6U and t = V - U. Split both bands t / 2 sites
past their lower endpoints. Avoiding the midpoint constrains the
lower sides. Avoiding 2V constrains the upper sides.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Use two terms from each lower side to reach 6U, or one
from each to reach 3U if the midpoint is forbidden. -/
theorem fifths_band_left {A X Y : Finset ℕ} {n U V t D : ℕ}
    (hU : 6 * U = n) (hV : 5 * V = n) (hw : U + t = V)
    (ha : Avoids A n) (hD : 1 ≤ D) (ht : 100 * D ≤ t)
    (hx : X ⊆ A ∩ Icc (U - D) (U + t / 2))
    (hy : Y ⊆ A ∩ Icc (2 * U - D) (2 * U + t / 2))
    (hsx : 2 ≤ X.card) (hsy : 2 ≤ Y.card) :
    X.card + Y.card ≤ 2 * (t / 2) + 2 ∧
      (Avoids A (n / 2) → X.card + Y.card ≤ 2 * (t / 2) + 1) := by
  have cx := card_le_card (hx.trans inter_subset_right)
  have cy := card_le_card (hy.trans inter_subset_right)
  rw [Nat.card_Icc] at cx cy
  constructor
  · have hempty : (∅ : Finset ℕ) ⊆ A ∩ Icc (3 * U) (3 * U) := empty_subset _
    have := ten_high_left_rank (i := 2) (j := 2) (k := 0) ha hx hy hempty
      (by omega) (by omega) (by omega) (by decide) (by decide) hsx hsy (by decide) (by omega)
    omega
  · intro hh
    by_contra! h
    obtain ⟨S, hS, _, he⟩ := ten_high_left_pair (s := n / 2) hx hy
      (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
    exact hh S (mem_powerset.mpr hS) he

/-- Two distinct terms from the upper side of the first band
can reach a target near twice its nominal endpoint. -/
private theorem fifths_band_pair {X : Finset ℕ} {a U s : ℕ}
    (hx : X ⊆ Ioc a U) (hsx : 2 ≤ X.card)
    (hl : U + a < s) (hu : s + 1 ≤ 2 * (a + X.card)) :
    ∃ P ⊆ X, (∑ x ∈ P, x) = s := by
  obtain ⟨Y, hy, hcard, htotal, hback⟩ := rank_reflect hx hsx
  have := card_le_card hx
  rw [Nat.card_Ioc] at this
  obtain ⟨x, hx', y, hy', hne, heq⟩ :=
    exists_distinct_pair (s := 2 * (U + 1) - s) hy (by omega) (by omega)
      (fun z hz => by have := mem_Icc.mp (hy hz); omega)
  obtain ⟨P, hp, _, hsum⟩ := hback {x, y} (insert_subset hx' (singleton_subset_iff.mpr hy'))
    (card_pair hne)
  rw [sum_pair hne] at hsum
  exact ⟨P, hp, by omega⟩

/-- The triangular lower bound supplies all three linear estimates
used for the upper sides. Stop once the sum reaches five times
the number of small terms. -/
private theorem fifths_band_prefix {E : Finset ℕ} {D : ℕ} (hE : E ⊆ Icc 1 D) :
    ∃ S ⊆ E, 2 * E.card ≤ (∑ x ∈ S, x) + 1 ∧ 3 * E.card ≤ (∑ x ∈ S, x) + 3 ∧
      5 * E.card ≤ (∑ x ∈ S, x) + 10 ∧ (∑ x ∈ S, x) ≤ 6 * D := by
  have hcard := card_le_card hE
  rw [Nat.card_Icc] at hcard
  rcases Nat.eq_zero_or_pos E.card with he | he
  · exact ⟨∅, empty_subset _, by simp [he]⟩
  by_cases h : 5 * E.card ≤ ∑ x ∈ E, x
  · obtain ⟨S, hs, hl, hu⟩ := exists_crossing_sum hE (by omega) h
    exact ⟨S, hs, by omega⟩
  refine ⟨E, Subset.rfl, ?_⟩
  have hsum := triangular_le_sum (E := E) (fun x hx => (mem_Icc.mp (hE hx)).1)
  by_cases h4 : 4 ≤ E.card
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h4
    rw [hd] at hsum
    simp only [Nat.add_mul, Nat.mul_add] at hsum
    have := Nat.le_mul_self d
    omega
  · have : E.card = 1 ∨ E.card = 2 ∨ E.card = 3 := by omega
    rcases this with h1 | h1 | h1 <;> rw [h1] at hsum <;> omega

/-- Five distinct terms of the first upper side suffice whenever
the target reaches the bound for an initial segment. -/
private theorem fifths_band_five {X : Finset ℕ} {a U s : ℕ}
    (hx : X ⊆ Ioc a U) (hsx : 5 ≤ X.card)
    (hl : 4 * U + a + 5 ≤ s) (hu : s + 10 ≤ 5 * (a + X.card)) :
    ∃ P ⊆ X, (∑ x ∈ P, x) = s := by
  obtain ⟨Y, hy, hcard, htotal, hback⟩ := rank_reflect hx hsx
  obtain ⟨Q, hq, hc, hs⟩ := exists_restricted_sum (s := 5 * (U + 1) - s) hy
    (by decide : 2 ≤ 5) (by omega) (by omega) (fun B _ _ => by omega)
  obtain ⟨P, hp, _, heq⟩ := hback Q hq hc
  exact ⟨P, hp, by omega⟩

/-- The partitions 1112 and 122 of five charge the same low terms.
Five terms from the first band alone bound the total when the
second band is truncated. Avoiding the next site beyond the cutoff
allows the stronger two-term estimate. -/
theorem fifths_band_right {A E X Y : Finset ℕ} {n U V t D : ℕ}
    (hU : 6 * U = n) (hV : 5 * V = n) (hw : U + t = V)
    (ha : Avoids A n) (hD : 1 ≤ D) (ht : 100 * D ≤ t)
    (he : E ⊆ A ∩ Icc 1 D)
    (hx : X ⊆ A ∩ Ioc (U + t / 2) (V + D))
    (hy : Y ⊆ A ∩ Ioc (2 * U + t / 2) (2 * V + D))
    (hsx : 5 ≤ X.card) (hsy : 2 ≤ Y.card) :
    E.card + X.card + Y.card + 2 * (t / 2) ≤ 3 * t ∧
      E.card + X.card + t / 2 ≤ t + 3 ∧
      (Y.card + t / 2 + 3 ≤ 2 * t → E.card + X.card + Y.card + 2 * (t / 2) < 3 * t) ∧
      (∀ M, M ≤ 2 * V → 2 * V ≤ M + D → Avoids A M → E.card + X.card + t / 2 ≤ t) := by
  obtain ⟨S, hs, hl, h3, h5, hu⟩ := fifths_band_prefix (he.trans inter_subset_right)
  let p := ∑ x ∈ S, x
  change 2 * E.card ≤ p + 1 at hl
  change 3 * E.card ≤ p + 3 at h3
  change 5 * E.card ≤ p + 10 at h5
  change p ≤ 6 * D at hu
  have hX := hx.trans inter_subset_right
  have hY := hy.trans inter_subset_right
  have hno {m : ℕ} (hm : Avoids A m) (P : Finset ℕ) (hp : P ⊆ X) (Q : Finset ℕ) (hq : Q ⊆ Y)
      (heq : p + (∑ x ∈ P, x) + (∑ y ∈ Q, y) = m) : False := by
    have hsmall (e : ℕ) (h : e ∈ S) := (mem_Icc.mp (mem_inter.mp (he (hs h))).2).2
    have h₁ (x : ℕ) (h : x ∈ P) := mem_Ioc.mp (hX (hp h))
    have h₂ (y : ℕ) (h : y ∈ Q) := mem_Ioc.mp (hY (hq h))
    apply ten_no_sum hm ((hs.trans he).trans inter_subset_left)
      ((hp.trans hx).trans inter_subset_left) ((hq.trans hy).trans inter_subset_left)
      (empty_subset A) (fun e m x l => by have := hsmall e m; have := h₁ x l; omega)
      (fun e m y l => by have := hsmall e m; have := h₂ y l; omega) (by simp)
      (fun x m y l => by have := h₁ x m; have := h₂ y l; omega) (by simp) (by simp)
    simpa only [sum_empty, add_zero] using heq
  have h₁ : 3 * X.card + Y.card + p + 4 * (t / 2) ≤ 5 * t + 2 := by
    by_contra! h
    obtain ⟨P, hp, Q, hq, R, hr, _, _, _, heq⟩ :=
      ten_rank_high (i := 3) (j := 1) (k := 0) (s := n - p) hX hY
        (empty_subset (Ioc 0 0)) (by decide) (by decide) (by omega) (by omega) (by decide)
        (by omega) (by omega)
    rw [subset_empty.mp hr, sum_empty] at heq
    exact hno ha P hp Q hq (by omega)
  have h₂ : X.card + 2 * Y.card + p + 3 * (t / 2) ≤ 5 * t := by
    by_contra! h
    obtain ⟨P, hp, Q, hq, R, hr, _, _, _, heq⟩ :=
      ten_rank_high (i := 1) (j := 2) (k := 0) (s := n - p) hX hY
        (empty_subset (Ioc 0 0)) (by decide) (by decide) (by omega) hsy (by decide)
        (by omega) (by omega)
    rw [subset_empty.mp hr, sum_empty] at heq
    exact hno ha P hp Q hq (by omega)
  have h₃ : 5 * X.card + p + 5 * (t / 2) ≤ 5 * t + 9 := by
    by_contra! h
    obtain ⟨P, hp, heq⟩ := fifths_band_five (s := n - p) hX hsx (by omega) (by omega)
    exact hno ha P hp ∅ (empty_subset _) (by rw [sum_empty]; omega)
  refine ⟨by omega, by omega, fun _ => by omega, ?_⟩
  intro M hlo hhi hM
  by_contra! h
  obtain ⟨P, hp, heq⟩ := fifths_band_pair (s := M - p) hX (by omega) (by omega) (by omega)
  exact hno hM P hp ∅ (empty_subset _) (by rw [sum_empty]; omega)

end Erdos361.Reciprocal
