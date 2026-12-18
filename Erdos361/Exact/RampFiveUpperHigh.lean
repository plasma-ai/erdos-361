module

public import Erdos361.Exact.RampFiveUpper
import Erdos361.Exact.OuterPairs

/-!
# Complementary upper bound for the ramp modulo five

Fix the smallest low nonmultiple and add it to each other low nonmultiple.
These sums index different complementary pairs. A sum at the midpoint
forces the midpoint to be absent.
Each index either costs an empty pair or is itself selected. Two
selected indices leave a deficit that must be a missing multiple.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Each selected index after the first forces a different missing
multiple in the prefix. -/
private theorem ramp_five_selected {n N : ℕ} {A W : Finset ℕ} (ha : Avoids A n)
    (hW : ∀ y ∈ W, y ∈ A ∧ N < y ∧ y ≤ n / 2 ∧ n ≤ 2 * y + N ∧ 5 ∣ y + 2 * n) :
    W.card ≤ (multiplesInInterval N 5 \ (A ∩ Finset.Icc 1 N)).card + 1 := by
  by_cases hw : W.Nonempty
  · obtain ⟨y, hy⟩ := hw
    obtain ⟨hyA, hyN, hyh, hylo, hy5⟩ := hW y hy
    let f (z : ℕ) := n - (y + z)
    have hmaps : Set.MapsTo f (W.erase y)
        (multiplesInInterval N 5 \ (A ∩ Finset.Icc 1 N) : Finset ℕ) := by
      intro z hz
      obtain ⟨hne, hzW⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzA, hzN, hzh, hzlo, hz5⟩ := hW z hzW
      have hdiv : 5 ∣ f z := by unfold f; omega
      have hf : 1 ≤ f z ∧ f z ≤ N := by unfold f; omega
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr
        ⟨f z / 5, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.mul_div_cancel' hdiv⟩, ?_⟩
      intro h
      have hnot : f z ∉ ({y, z} : Finset ℕ) := by simp; omega
      have hp : ({y, z} : Finset ℕ) ⊆ A :=
        Finset.insert_subset hyA (Finset.singleton_subset_iff.mpr hzA)
      apply ha (insert (f z) {y, z}) (Finset.mem_powerset.mpr
        (Finset.insert_subset (Finset.mem_inter.mp h).1 hp))
      rw [Finset.sum_insert hnot, Finset.sum_pair hne.symm]
      unfold f
      omega
    have hinj : Set.InjOn f (W.erase y) := by
      intro z hz v hv heq
      have hzh := (hW z (Finset.mem_erase.mp hz).2).2.2.1
      have hvh := (hW v (Finset.mem_erase.mp hv).2).2.2.1
      unfold f at heq
      omega
    have hcard := Finset.card_le_card_of_injOn f hmaps hinj
    rw [Finset.card_erase_of_mem hy] at hcard
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hw]

/-- All the low nonmultiples count against the empty pairs or against
the selected indices, including the midpoint. -/
private theorem ramp_five_low_high {n N : ℕ} {A E : Finset ℕ} (h6 : 6 ∣ n)
    (hu : 2 * N < n) (ha : Avoids A n)
    (hE : ∀ x ∈ E, x ∈ A ∧ x ≤ N ∧ 5 ∣ x + n ∧ n ≤ 4 * x + N + 1 ∧
        N < 2 * x + 1 ∧ x ≤ (n + 10) / 4) :
    E.card ≤ ((Finset.Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)).card +
      (multiplesInInterval N 5 \ (A ∩ Finset.Icc 1 N)).card + 1 := by
  by_cases he : E.Nonempty
  · let x := E.min' he
    have hx : x ∈ E := E.min'_mem he
    obtain ⟨hxA, hxN, hx5, hxlo, hxsep, hxhi⟩ := hE x hx
    let Y := insert (n / 2) ((E.erase x).image (x + ·))
    have hsum (y : ℕ) (hy : y ∈ (E.erase x).image (x + ·)) :
        N < y ∧ y ≤ n / 2 ∧ n ≤ 2 * y + N ∧ 5 ∣ y + 2 * n ∧ n - y ∉ A := by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hne, hzE⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzA, hzN, hz5, hzlo, _, hzhi⟩ := hE z hzE
      have hmin : x ≤ z := E.min'_le z hzE
      have hgap : x + 5 ≤ z := by omega
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      intro h
      have hnot : n - (x + z) ∉ ({x, z} : Finset ℕ) := by simp; omega
      have hp : ({x, z} : Finset ℕ) ⊆ A :=
        Finset.insert_subset hxA (Finset.singleton_subset_iff.mpr hzA)
      apply ha (insert (n - (x + z)) {x, z})
        (Finset.mem_powerset.mpr (Finset.insert_subset h hp))
      rw [Finset.sum_insert hnot, Finset.sum_pair hne.symm]
      omega
    by_cases hmid : n / 2 ∈ (E.erase x).image (x + ·)
    · have hnot := (hsum _ hmid).2.2.2.2
      have hm : n - n / 2 = n / 2 := by omega
      have hmiss : n / 2 ∉ A := by rwa [hm] at hnot
      have hne : ((Finset.Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)).Nonempty :=
        ⟨n / 2, Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩, hmiss, hnot⟩⟩
      have hpos := Finset.card_pos.mpr hne
      obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hmid
      obtain ⟨hne, hzE⟩ := Finset.mem_erase.mp hz
      obtain ⟨_, _, hz5, _, _, hzhi⟩ := hE z hzE
      have hmin : x ≤ z := E.min'_le z hzE
      have hsub : E ⊆ {x, z} := by
        intro w hw
        have hwmin : x ≤ w := E.min'_le w hw
        obtain ⟨_, _, hw5, _, _, hwhi⟩ := hE w hw
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hne.symm] at hle
      omega
    have hcard : Y.card = E.card := by
      have hinj : Function.Injective (x + ·) := fun _ _ => Nat.add_left_cancel
      unfold Y
      rw [Finset.card_insert_of_notMem hmid, Finset.card_image_of_injective _ hinj,
        Finset.card_erase_of_mem hx]
      have := Finset.card_pos.mpr (show E.Nonempty from ⟨x, hx⟩)
      omega
    have hempty : Y \ A ⊆ (Finset.Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A) := by
      intro y hy
      obtain ⟨hyY, hnot⟩ := Finset.mem_sdiff.mp hy
      rcases Finset.mem_insert.mp hyY with rfl | h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩,
          hnot, by rwa [show n - n / 2 = n / 2 by omega]⟩
      · obtain ⟨hyN, hyh, _, _, hmiss⟩ := hsum y h
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hyN, hyh⟩, hnot, hmiss⟩
    have hsel : (Y ∩ A).card ≤ (multiplesInInterval N 5 \ (A ∩ Finset.Icc 1 N)).card + 1 := by
      apply ramp_five_selected ha
      intro y hy
      obtain ⟨hyY, hyA⟩ := Finset.mem_inter.mp hy
      rcases Finset.mem_insert.mp hyY with rfl | h
      · exact ⟨hyA, by omega, le_rfl, by omega, by omega⟩
      · obtain ⟨hyN, hyh, hlo, hdiv, _⟩ := hsum y h
        exact ⟨hyA, hyN, hyh, hlo, hdiv⟩
    have := Finset.card_le_card hempty
    have := Finset.card_sdiff_add_card_inter Y A
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

/-- The upper bound uses the first progression site at or above n / 4,
including the case n ≡ 2 modulo four. -/
theorem ramp_five_upper_high_of_separated {n N : ℕ} {A : Finset ℕ} (h6 : 6 ∣ n) (hu : 2 * N < n)
    (hA : A ⊆ Finset.Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hclass : ∀ x ∈ A ∩ Finset.Icc 1 N, 5 ∣ x ∨
      (5 ∣ x + n ∧ n ≤ 4 * x + N + 1 ∧ N < 2 * x + 1)) :
    A.card ≤ n / 2 - N + (N / 5 + ((N + n) / 5 - (n + 3) / 4)) + 1 := by
  let C := A ∩ Finset.Icc 1 N
  let E := (C.filter (fun x => ¬ 5 ∣ x)).filter (· ≤ (n + 10) / 4)
  have hE : ∀ x ∈ E, x ∈ A ∧ x ≤ N ∧ 5 ∣ x + n ∧ n ≤ 4 * x + N + 1 ∧
        N < 2 * x + 1 ∧ x ≤ (n + 10) / 4 := by
    intro x hx
    obtain ⟨hxT, htop⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxC, hx5⟩ := Finset.mem_filter.mp hxT
    obtain ⟨hdiv, hlo, hsep⟩ := (hclass x hxC).resolve_left hx5
    obtain ⟨hxA, hxN⟩ := Finset.mem_inter.mp hxC
    exact ⟨hxA, (Finset.mem_Icc.mp hxN).2, hdiv, hlo, hsep, htop⟩
  have hlow := ramp_five_low_high h6 hu ha hE
  have hcount : C.card + (multiplesInInterval N 5 \ C).card ≤
      N / 5 + ((N + n) / 5 - ((n + 10) / 4 + n) / 5) + E.card :=
    ramp_five_accounting_at ((n + 10) / 4) Finset.inter_subset_right
      fun x hx => (hclass x hx).imp_right And.left
  have hpairs := outer_pairs (N := N) (by omega) hA ha
  have hfloor : ((n + 10) / 4 + n) / 5 = (n + 3) / 4 := by omega
  unfold C at hcount
  omega

/-- Above half, the rows of the prefix and the complementary pairs
permit only one additional site beyond the strict ramp count. -/
theorem ramp_five_upper_high {n N : ℕ} {A : Finset ℕ} (h12 : 12 ∣ n) (hu : 3 * N < n)
    (hA : A ⊆ Finset.Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hclass : ∀ x ∈ A ∩ Finset.Icc 1 N, 5 ∣ x ∨ (5 ∣ x + n ∧ 4 * (n / 4) ≤ 4 * x + N)) :
    A.card ≤ n / 2 - N + (N / 5 + ((N + n) / 5 - n / 4)) + 1 := by
  have h := ramp_five_upper_high_of_separated (by omega : 6 ∣ n) (N := N)
    (by omega) hA ha fun x hx => (hclass x hx).imp_right fun h => ⟨h.1, by omega, by omega⟩
  rwa [show (n + 3) / 4 = n / 4 by omega] at h

/-- At two thirds the two classes yield the same upper bound as the
interval, whether or not the target is divisible by four. -/
theorem ramp_five_upper_endpoint {n N : ℕ} {A : Finset ℕ} (h6 : 6 ∣ n) (h5 : ¬ 5 ∣ n)
    (hN : N = n / 3 - 1) (hn : 120 ≤ n) (hA : A ⊆ Finset.Icc 1 (n - N - 1))
    (ha : Avoids A n)
    (hclass : ∀ x ∈ A ∩ Finset.Icc 1 N, 5 ∣ x ∨ (5 ∣ x + n ∧ n ≤ 4 * x + N + 1)) :
    A.card ≤ n / 4 + 1 := by
  have h := ramp_five_upper_high_of_separated h6 (N := N) (by omega) hA ha fun x hx =>
    (hclass x hx).imp_right fun h => ⟨h.1, h.2, by omega⟩
  have hsum : N / 5 + (N + n) / 5 = N := by
    by_contra hne
    exact h5 ⟨3 * (N / 5 + 1), by omega⟩
  have hceil : n / 4 + (n + 3) / 4 = n / 2 := by
    by_cases h4 : 4 ∣ n <;> omega
  omega

end Erdos361.Reciprocal
