module

public import Erdos361.Exact.HalfExact
import Erdos361.Exact.BandCountMiddle
import Erdos361.Exact.Prefix
import Erdos361.Exact.RestrictedSum
import Mathlib.Tactic.Linarith

/-!
# The active lower cutoff on the fifth band

The reflected target may exceed the width of the upper interval.
The restricted-sum estimate covers the first width and the dense
interval estimate covers the remaining targets.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The low terms reach the triangular threshold for five high
terms with at most h holes. -/
private theorem fifth_active_prefix {E : Finset ℕ} {h z B : ℕ}
    (hE : E ⊆ Finset.Icc 1 (z + B)) (he : h + triangularInverse (z + 9) < E.card) :
    ∃ S ⊆ E, z + 5 * h + 10 ≤ (∑ x ∈ S, x) ∧
      (∑ x ∈ S, x) ≤ z + 5 * h + 9 + (z + B) := by
  let L := triangularInverse (z + 9)
  have hL : z + 9 < (L + 1) * (L + 2) / 2 := (triangularInverse_spec _).2
  have hstep : 3 ≤ L := by
    by_contra! h
    have := Nat.mul_le_mul (show L + 1 ≤ 3 by omega) (show L + 2 ≤ 4 by omega)
    omega
  have hsq : h ≤ h * h := by
    by_cases hh : h = 0
    · simp [hh]
    · exact Nat.le_mul_of_pos_left _ (by omega)
  have htri : (L + 1) * (L + 2) + 10 * h ≤ (h + L + 1) * (h + L + 2) := by
    nlinarith only [hsq, Nat.mul_le_mul_right h hstep]
  have hz : z + 5 * h + 9 < (h + L + 1) * (h + L + 2) / 2 := by omega
  obtain ⟨D, hD, hc⟩ := Finset.exists_subset_card_eq (show h + L + 1 ≤ E.card from he)
  obtain ⟨S, hS, hlo, hhi⟩ := exists_prefix_sum (hD.trans hE) hz (by omega)
  exact ⟨S, hS.trans hD, by omega, by omega⟩

/-- Reflect the upper interval into [1,N-v]. The two sum estimates
overlap because the interval is dense. -/
private theorem fifth_active_sum {T : Finset ℕ} {N v h s : ℕ}
    (hT : T ⊆ Finset.Ioc v N) (hh : h = N - v - T.card)
    (hwidth : 5 * (h + 5) ≤ N - v)
    (hlo : 5 * h + 15 ≤ s) (hhi : s + 25 * (h + 5) ≤ 5 * (N - v)) :
    ∃ U ⊆ T, (∑ x ∈ U, x) + s = 5 * (N + 1) := by
  let f (x : ℕ) := N + 1 - x
  have hinj : (T : Set ℕ).InjOn f := by
    intro x hx y hy hxy
    have hx' := Finset.mem_Ioc.mp (hT hx)
    have hy' := Finset.mem_Ioc.mp (hT hy)
    unfold f at hxy
    omega
  have hsub : T.image f ⊆ Finset.Icc 1 (N - v) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_Ioc.mp (hT hy)
    unfold f
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hc := Finset.card_image_of_injOn hinj
  obtain ⟨R, hR, hcard, hsum⟩ : ∃ R ⊆ T.image f, R.card = 5 ∧ ∑ x ∈ R, x = s := by
    by_cases hsmall : s ≤ N - v
    · exact exists_restricted_sum hsub (by decide) (by omega) (by omega) (fun _ _ _ => by omega)
    have hsub' : T.image f ⊆ Finset.Ioc 0 (N - v) := hsub
    have hh' : h = N - v - 0 - (T.image f ∩ Finset.Ioc 0 (N - v)).card := by
      rw [Finset.inter_eq_left.mpr hsub', hc, Nat.sub_zero, hh]
    obtain ⟨R, hR, hcard, hsum⟩ :=
      exists_dense_interval_sum (by decide : 2 ≤ 5) hh' (by omega : 5 * (0 + h + 5) ≤ s)
        (by omega)
    exact ⟨R, hR.trans Finset.inter_subset_left, hcard, hsum⟩
  obtain ⟨U, hU, rfl⟩ := Finset.subset_image_iff.mp hR
  have hinjU : (U : Set ℕ).InjOn f := hinj.mono hU
  rw [Finset.card_image_of_injOn hinjU] at hcard
  rw [Finset.sum_image hinjU] at hsum
  refine ⟨U, hU, ?_⟩
  rw [← hsum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _x ∈ U, (N + 1) := Finset.sum_congr rfl fun x hx => by
      have := Finset.mem_Ioc.mp (hT (hU hx))
      unfold f
      omega
    _ = 5 * (N + 1) := by rw [Finset.sum_const, smul_eq_mul, hcard]

/-- The separation from the reciprocal upper endpoint leaves room
to realize every possible overshoot by five reflected terms. -/
private theorem fifth_active_room {n N H B v z : ℕ}
    (hl : 4 * n ≤ 21 * (N + 1)) (hholes : 100000000 * (H + 1) ≤ n)
    (hB : B = 5 * (5 * (H + 5) + 2)) (hv : v = n / 6 + 5 * B) (hz : z = n - 5 * N) :
    v + 5 * (H + 5) ≤ N ∧ z + 5 * H + 14 + B + 25 * (H + 5) ≤ 5 * (N - v) := by
  omega

/-- A sufficiently dense upper interval gives the active bound
from the join at 4/21 through the reciprocal endpoint. -/
theorem fifth_active_upper {n N : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (_hn : 100000000 ≤ n) (hl : 4 * n ≤ 21 * (N + 1)) (hu : 5 * N ≤ n)
    (hA : A ⊆ Finset.Icc 1 N) (ha : Avoids A n)
    (hholes : 100000000 * ((Finset.Ioc (n / 6) N \ A).card + 1) ≤ n) :
    A.card ≤ N - n / 6 + 3 + triangularInverse (n - 5 * N + 9) := by
  let u := n / 6
  let z := n - 5 * N
  let H := (Finset.Ioc u N \ A).card
  let B := 5 * (5 * (H + 5) + 2)
  let v := u + 5 * B
  let U := A.filter (· ≤ v)
  let T := A.filter (fun x => ¬ x ≤ v)
  let E := U.filter (· < z + B)
  let C := U.filter (fun x => ¬ x < z + B)
  have hsplit : U.card + T.card = A.card := A.card_filter_add_card_filter_not (· ≤ v)
  have hsplit' : E.card + C.card = U.card := U.card_filter_add_card_filter_not (· < z + B)
  have hUA : U ⊆ A := Finset.filter_subset _ _
  have hTA : T ⊆ A := Finset.filter_subset _ _
  have hEA : E ⊆ A := (Finset.filter_subset _ _).trans hUA
  have hCA : C ⊆ A := (Finset.filter_subset _ _).trans hUA
  have hE : E ⊆ Finset.Icc 1 (z + B) := fun _ hx => Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp (hA (hEA hx))).1, Nat.le_of_lt (Finset.mem_filter.mp hx).2⟩
  have hC : C ⊆ Finset.Icc 1 v := fun _ hx => Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp (hA (hCA hx))).1, (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2⟩
  have hT : T ⊆ Finset.Ioc v N := fun _ hx => Finset.mem_Ioc.mpr
    ⟨Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2, (Finset.mem_Icc.mp (hA (hTA hx))).2⟩
  have hH : H = N - u - (A ∩ Finset.Ioc u N).card := by
    have hcount := Finset.card_sdiff_add_card_inter (Finset.Ioc u N) A
    rw [Nat.card_Ioc, Finset.inter_comm] at hcount
    unfold H
    omega
  have hmiddle := band_middle_card_le (by decide : 2 ≤ 5) (by omega : n = (5 + 1) * u)
    (by omega : n ≤ 5 * N + z) ha hCA hC hH (B := B) rfl rfl
    (fun _ hx => Nat.le_of_not_gt (Finset.mem_filter.mp hx).2)
  let h := N - v - T.card
  have hle : h ≤ H := by
    unfold h H
    rw [← Nat.card_Ioc (a := v) (b := N), ← Finset.card_sdiff_of_subset hT]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hl, hr⟩ := Finset.mem_Ioc.mp hmem
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, hr⟩, ?_⟩
    · unfold v at hl
      omega
    · exact fun h' => hnot (Finset.mem_filter.mpr ⟨h', Nat.not_le_of_gt hl⟩)
  change 100000000 * (H + 1) ≤ n at hholes
  obtain ⟨hv, hroom⟩ := fifth_active_room (v := v) (B := B) (z := z) hl hholes rfl rfl rfl
  have hsize := Finset.card_le_card hT
  rw [Nat.card_Ioc] at hsize
  have hlow : E.card ≤ h + triangularInverse (z + 9) := by
    by_contra! he
    obtain ⟨S, hS, hlo, hhi⟩ := fifth_active_prefix hE he
    let s := 5 + (∑ x ∈ S, x) - z
    have hwidth : 5 * (h + 5) ≤ N - v := by omega
    have hfull : s + 25 * (h + 5) ≤ 5 * (N - v) := by
      unfold s
      omega
    obtain ⟨D, hD, hsum⟩ := fifth_active_sum hT rfl hwidth (by omega) hfull
    have hdis : Disjoint S D :=
      Finset.disjoint_left.mpr fun x hx hy =>
        (Finset.mem_Ioc.mp (hT (hD hy))).1.not_ge
          (Finset.mem_filter.mp ((Finset.filter_subset _ _ : E ⊆ U) (hS hx))).2
    apply ha (S ∪ D) (Finset.mem_powerset.mpr (Finset.union_subset (hS.trans hEA) (hD.trans hTA)))
    rw [Finset.sum_union hdis]
    omega
  unfold h z at hlow
  unfold u at *
  omega

end Erdos361.Reciprocal
