module

public import Erdos361.Exact.HalfExact
import Erdos361.Exact.BandCountMiddle
import Erdos361.Exact.Prefix
import Erdos361.Exact.Separation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The dense interval from 3/7 up to 1/2

Pairs through N bound the sum of the small terms. After bounding the
number of middle terms, use pairs above them through the actual cutoff
M to rule out any excess. This works for both N and its reflection.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- A first crossing leaves a deficit supplied by two distinct terms
of the dense interval. -/
private theorem final_interval_small {A E : Finset ℕ} {n N H z B : ℕ}
    (hl : 3 * n ≤ 7 * N) (hd : 10000 * (H + 1) ≤ n) (ha : Avoids A n)
    (hH : H = N - n / 3 - (A ∩ Ioc (n / 3) N).card)
    (hz : z = n - 2 * N) (hB : B = 2 * (2 * (H + 2) + 2))
    (hEA : E ⊆ A) (hE : E ⊆ Icc 1 (z + B)) : (∑ x ∈ E, x) ≤ z + 2 * H := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert x E hx ih =>
    have hprev := ih ((subset_insert x E).trans hEA) ((subset_insert x E).trans hE)
    have hle := (mem_Icc.mp (hE (mem_insert_self x E))).2
    by_contra! h
    apply no_intermediate_sum ha hEA _ hH
    · rw [sum_insert hx]
      omega
    · omega
    · intro y hy
      have := (mem_Icc.mp (hE hy)).2
      omega

/-- All but at most eight small terms cost at least eight units
of the sum. This leaves room for the second pair count. -/
private theorem final_interval_few {E : Finset ℕ} {n N H : ℕ}
    (hl : 3 * n ≤ 7 * N) (hd : 10000 * (H + 1) ≤ n)
    (hs : (∑ x ∈ E, x) ≤ n - 2 * N + 2 * H) : 50 * E.card ≤ n := by
  let D := E.filter (· < 8)
  let F := E.filter (fun x => ¬ x < 8)
  have hsplit : D.card + F.card = E.card := E.card_filter_add_card_filter_not (· < 8)
  have hD : D ⊆ range 8 := fun _ hx => mem_range.mpr (mem_filter.mp hx).2
  have hsmall := card_le_card hD
  rw [card_range] at hsmall
  have hF : F.card * 8 ≤ ∑ x ∈ F, x := by
    simpa only [smul_eq_mul] using card_nsmul_le_sum F (fun x => x) 8
      (fun _ hx => Nat.le_of_not_gt (mem_filter.mp hx).2)
  have hsum := sum_le_sum_of_subset (f := fun x => x) (show F ⊆ E from filter_subset _ _)
  omega

private theorem final_interval_bound {A : Finset ℕ} {N M n : ℕ}
    (h6 : 6 ∣ n) (hl : 3 * n ≤ 7 * N) (hu : 2 * N < n)
    (hlo : N ≤ M) (hhi : M ≤ n - N - 1)
    (hA : A ⊆ Icc 1 M) (ha : Avoids A n)
    (hd : 10000 * ((Ioc (n / 3) N \ A).card + 1) ≤ n) :
    A.card ≤ min M (n / 2) - n / 3 + 1 + triangularInverse (n - 2 * M) := by
  let H := (Ioc (n / 3) N \ A).card
  let z := n - 2 * N
  let B := 2 * (2 * (H + 2) + 2)
  let v := n / 3 + 2 * B
  let E := A ∩ Icc 1 (z + B)
  let C := A ∩ Ioc (z + B) v
  let T := A ∩ Ioc v M
  change 10000 * (H + 1) ≤ n at hd
  have hsplit : A.card ≤ E.card + C.card + T.card := by
    have hsub : A ⊆ E ∪ C ∪ T := by
      intro x hx
      obtain ⟨h1, hM⟩ := mem_Icc.mp (hA hx)
      simp only [E, C, T, mem_union, mem_inter, mem_Icc, mem_Ioc, hx, true_and]
      omega
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hH : H = N - n / 3 - (A ∩ Ioc (n / 3) N).card := by
    have hcount := card_sdiff_add_card_inter (Ioc (n / 3) N) A
    rw [Nat.card_Ioc, inter_comm] at hcount
    unfold H
    omega
  have hC : C ⊆ Icc 1 v := fun _ hx =>
    mem_Icc.mpr ⟨(mem_Icc.mp (hA (mem_inter.mp hx).1)).1, (mem_Ioc.mp (mem_inter.mp hx).2).2⟩
  have hmiddle := band_middle_card_le (C := C) (by decide : 2 ≤ 2)
    (by omega : n = (2 + 1) * (n / 3)) (by omega : n ≤ 2 * N + z) ha
    inter_subset_left hC hH (B := B) rfl rfl
    (fun _ hx => (mem_Ioc.mp (mem_inter.mp hx).2).1.le)
  have hEA : E ⊆ A := inter_subset_left
  have hE : E ⊆ Icc 1 (z + B) := inter_subset_right
  have hsum := final_interval_small hl hd ha hH (z := z) rfl rfl hEA hE
  have hfew := final_interval_few hl hd hsum
  have htop := card_le_card (show T ⊆ Ioc v M from inter_subset_right)
  rw [Nat.card_Ioc] at htop
  have hv : v = n / 3 + 8 * H + 24 := by unfold v B; omega
  by_contra! h
  have hpair : n + 1 ≤ 2 * (T.card + v) + ∑ x ∈ E, x := by
    by_cases he : E.card ≤ triangularInverse (n - 2 * M)
    · omega
    obtain ⟨S, hS, hs, _⟩ := exists_prefix_sum hE (triangularInverse_spec _).2
      (Nat.lt_of_not_ge he)
    have := sum_le_sum_of_subset (f := fun x => x) hS
    omega
  apply no_intermediate_sum ha hEA _ (P := M) (u := v) (H := M - v - T.card) rfl
  · omega
  · omega
  · have hsmall : z + B ≤ v := by unfold v B z; omega
    exact fun _ hx => (mem_Icc.mp (hE hx)).2.trans hsmall

/-- The interval upper bound below one half needs only the missing
sites above n / 3 through the cutoff. -/
theorem final_interval_upper {A : Finset ℕ} {N n : ℕ}
    (h6 : 6 ∣ n) (hl : 3 * n ≤ 7 * N) (hu : 2 * N < n)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hd : 10000 * ((Ioc (n / 3) N \ A).card + 1) ≤ n) :
    A.card ≤ N - n / 3 + 1 + triangularInverse (n - 2 * N) := by
  simpa only [min_eq_left (show N ≤ n / 2 by omega)] using
    final_interval_bound h6 hl hu le_rfl (by omega) hA ha hd

/-- At the reflected cutoff the same prefix condition gives the
constant upper count. -/
theorem final_interval_upper_high {A : Finset ℕ} {N n : ℕ}
    (h6 : 6 ∣ n) (hl : 3 * n ≤ 7 * N) (hu : 2 * N < n)
    (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hd : 10000 * ((Ioc (n / 3) N \ A).card + 1) ≤ n) :
    A.card ≤ n / 6 + 1 := by
  have h := final_interval_bound h6 hl hu (by omega) le_rfl hA ha hd
  rw [show n - 2 * (n - N - 1) = 0 by omega,
    show triangularInverse 0 = 0 by simp [triangularInverse]] at h
  omega

end Erdos361.Reciprocal
