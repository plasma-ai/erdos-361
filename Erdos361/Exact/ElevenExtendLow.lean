module

public import Erdos361.Exact.HalfExact
import Erdos361.Exact.BandCountLower
import Erdos361.Exact.BandCountMiddle
import all Erdos361.Exact.BandCountTop

/-!
# The active lower count below one third

The gap between three times the endpoint and the target may exceed
the width of the dense interval. A low prefix that overshoots by more
than this width has a complement in the interior of the triple sums.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- A low prefix reaching the triangular threshold can be completed
either by reflection at the top or by three terms of the dense interval. -/
private theorem eleven_extend_prefix {n N H B v h : ℕ} {A E T : Finset ℕ}
    (hn : 1000000 ≤ n) (hl : 3 * n ≤ 10 * N) (hu : 3 * N ≤ n)
    (ha : Avoids A n) (hH : H = N - n / 4 - (A ∩ Ioc (n / 4) N).card)
    (hh : 100000 * H ≤ n) (hB : B = 3 * (3 * (H + 3) + 2)) (hv : v = n / 4 + 3 * B)
    (hEA : E ⊆ A) (hE : E ⊆ Icc 1 (n - 3 * N + B)) (hTA : T ⊆ A) (hT : T ⊆ Ioc v N)
    (ht : h = N - v - T.card) (hle : h ≤ H) :
    E.card ≤ h + triangularInverse (n - 3 * N + 2) := by
  by_contra! he
  have htri := (triangularInverse_spec (n - 3 * N + 2)).2
  obtain ⟨S, hS, hlo, hhi⟩ := band_prefix (by decide : 2 ≤ 3) hE he (by omega)
  have hsmall (x : ℕ) (hx : x ∈ S) : x ≤ n / 4 := by
    have := (mem_Icc.mp (hE (hS hx))).2
    omega
  by_cases hwidth : 3 + (∑ x ∈ S, x) - (n - 3 * N) ≤ N - v
  · exact band_reflection (by decide : 2 ≤ 3) ha (hS.trans hEA)
      (fun x hx => (hsmall x hx).trans (by omega)) hTA hT ht (by omega) hwidth (by omega)
  obtain ⟨D, hD, _, hsum⟩ := exists_dense_interval_sum (by decide : 2 ≤ 3) hH
    (by omega : 3 * (n / 4 + H + 3) ≤ n - ∑ x ∈ S, x) (by omega)
  have hdis : Disjoint S D := disjoint_left.mpr fun x hx hy =>
    (mem_Ioc.mp (mem_inter.mp (hD hy)).2).1.not_ge (hsmall x hx)
  apply ha (S ∪ D) (mem_powerset.mpr (union_subset (hS.trans hEA) (hD.trans inter_subset_left)))
  rw [sum_union hdis, hsum]
  omega

/-- Separate the low terms from the middle terms and the upper interval.
The number of low terms in excess of the triangular allowance is bounded
by the number of missing sites in the upper interval. -/
theorem third_interval_low_upper {n N : ℕ} {A : Finset ℕ}
    (hd : 4 ∣ n) (hn : 1000000 ≤ n) (hl : 3 * n ≤ 10 * N) (hu : 3 * N ≤ n)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n) (hh : 100000 * (Ioc (n / 4) N \ A).card ≤ n) :
    A.card ≤ N - n / 4 + 2 + triangularInverse (n - 3 * N + 2) := by
  let H := (Ioc (n / 4) N \ A).card
  let B := 3 * (3 * (H + 3) + 2)
  let v := n / 4 + 3 * B
  let U := A.filter (· ≤ v)
  let T := A.filter (fun x => ¬ x ≤ v)
  let E := U.filter (· < n - 3 * N + B)
  let C := U.filter (fun x => ¬ x < n - 3 * N + B)
  have hsplit : U.card + T.card = A.card := A.card_filter_add_card_filter_not (· ≤ v)
  have hsplit' : E.card + C.card = U.card :=
    U.card_filter_add_card_filter_not (· < n - 3 * N + B)
  have hUA : U ⊆ A := filter_subset _ _
  have hTA : T ⊆ A := filter_subset _ _
  have hEA : E ⊆ A := (filter_subset _ _).trans hUA
  have hCA : C ⊆ A := (filter_subset _ _).trans hUA
  have hE : E ⊆ Icc 1 (n - 3 * N + B) := fun _ hx => mem_Icc.mpr
    ⟨(mem_Icc.mp (hA (hEA hx))).1, Nat.le_of_lt (mem_filter.mp hx).2⟩
  have hC : C ⊆ Icc 1 v := fun _ hx => mem_Icc.mpr
    ⟨(mem_Icc.mp (hA (hCA hx))).1, (mem_filter.mp (mem_filter.mp hx).1).2⟩
  have hT : T ⊆ Ioc v N := fun _ hx => mem_Ioc.mpr
    ⟨Nat.lt_of_not_ge (mem_filter.mp hx).2, (mem_Icc.mp (hA (hTA hx))).2⟩
  have hH : H = N - n / 4 - (A ∩ Ioc (n / 4) N).card := by
    have hcount := card_sdiff_add_card_inter (Ioc (n / 4) N) A
    rw [Nat.card_Ioc, inter_comm] at hcount
    unfold H
    omega
  have hmiddle := band_middle_card_le (by decide : 2 ≤ 3) (by omega : n = (3 + 1) * (n / 4))
    (by omega : n ≤ 3 * N + (n - 3 * N)) ha hCA hC hH (B := B) rfl rfl
    (fun _ hx => Nat.le_of_not_gt (mem_filter.mp hx).2)
  have hle : N - v - T.card ≤ H := by
    unfold H
    rw [← Nat.card_Ioc (a := v) (b := N), ← card_sdiff_of_subset hT]
    apply card_le_card
    intro x hx
    obtain ⟨hmem, hnot⟩ := mem_sdiff.mp hx
    obtain ⟨hl, hr⟩ := mem_Ioc.mp hmem
    refine mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨?_, hr⟩, ?_⟩
    · unfold v at hl
      omega
    · exact fun h' => hnot (mem_filter.mpr ⟨h', Nat.not_le_of_gt hl⟩)
  have hlow := eleven_extend_prefix hn hl hu ha hH hh rfl rfl hEA hE hTA hT rfl hle
  have hsize := card_le_card hT
  rw [Nat.card_Ioc] at hsize
  change 100000 * H ≤ n at hh
  have hv : v ≤ N := by unfold v B; omega
  omega

/-- The interval and the initial segment provide a witness whether or
not a competing modular construction is available. -/
theorem third_interval_low_lower {n N : ℕ} (hd : 4 ∣ n) (hn : 1000000 ≤ n)
    (hl : 3 * n ≤ 10 * N) (hu : 3 * N ≤ n) :
    N - n / 4 + 2 + triangularInverse (n - 3 * N + 2) ≤ intervalMaximumSize N n := by
  let L := triangularInverse (n - 3 * N + 2)
  have htri : L * (L + 1) / 2 ≤ n - 3 * N + 2 := (triangularInverse_spec _).1
  have hL : L ≤ n / 4 - 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left L (show 2 ≤ L + 1 by omega)
    omega
  have hlow := band_lower (k := 3) (n := n) (u := n / 4) (by decide) (by omega)
    (by omega) (by omega) hu hL (by omega)
  change N - n / 4 + 2 + L ≤ _
  omega

/-- The prefix bound at the lower cutoff of the order-eleven extension. -/
theorem eleven_extend_low_upper {n N : ℕ} {A : Finset ℕ}
    (hd : 4 ∣ n) (hn : 1000000 ≤ n) (hl : 305 * n ≤ 1000 * N) (hu : 3 * N ≤ n)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n) (hh : 100000 * (Ioc (n / 4) N \ A).card ≤ n) :
    A.card ≤ N - n / 4 + 2 + triangularInverse (n - 3 * N + 2) :=
  third_interval_low_upper hd hn (by omega) hu hA ha hh

/-- The matching construction on the order-eleven extension. -/
theorem eleven_extend_low_lower {n N : ℕ} (hd : 4 ∣ n) (hn : 1000000 ≤ n)
    (hl : 305 * n ≤ 1000 * N) (hu : 3 * N ≤ n) :
    N - n / 4 + 2 + triangularInverse (n - 3 * N + 2) ≤ intervalMaximumSize N n :=
  third_interval_low_lower hd hn (by omega) hu

/-- The interval and an initial segment attain the sharp count. -/
theorem eleven_extend_low {n N : ℕ} (hd : 4 ∣ n) (hn : 1000000 ≤ n)
    (hl : 305 * n ≤ 1000 * N) (hu : 3 * N ≤ n)
    (hstable : ∀ A ⊆ Icc 1 N, Avoids A n → N - n / 4 ≤ A.card →
      100000 * (Ioc (n / 4) N \ A).card ≤ n) :
    intervalMaximumSize N n = N - n / 4 + 2 + triangularInverse (n - 3 * N + 2) := by
  refine le_antisymm (intervalMaximumSize_le ?_) (eleven_extend_low_lower hd hn hl hu)
  intro A hA ha
  by_cases hsize : N - n / 4 ≤ A.card
  · exact eleven_extend_low_upper hd hn hl hu hA ha (hstable A hA ha hsize)
  · omega

end Erdos361.Reciprocal
