module

public import Erdos361.Exact.SevenAccounting
import Erdos361.Exact.OuterPairs

/-!
# Complementary upper bound for the ramp modulo seven

Starting from a low nonmultiple z, add the smallest such term x
once or twice. Each chain either encounters an empty pair or ends
at a selected site near the midpoint. Distinct selected sites give
different holes in the progression of multiples.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Each selected index after the first forces a different missing
multiple in the prefix. -/
private theorem seven_selected {n N : ℕ} {A W : Finset ℕ} (ha : Avoids A n)
    (hW : ∀ y ∈ W, y ∈ A ∧ N < y ∧ y ≤ n / 2 ∧ n ≤ 2 * y + N ∧ 7 ∣ y + 3 * n) :
    W.card ≤ (multiplesInInterval N 7 \ (A ∩ Finset.Icc 1 N)).card + 1 := by
  by_cases hw : W.Nonempty
  · obtain ⟨y, hy⟩ := hw
    obtain ⟨hyA, hyN, hyh, hylo, hy7⟩ := hW y hy
    let f (z : ℕ) := n - (y + z)
    have hmaps : Set.MapsTo f (W.erase y)
        (multiplesInInterval N 7 \ (A ∩ Finset.Icc 1 N) : Finset ℕ) := by
      intro z hz
      obtain ⟨hne, hzW⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzA, hzN, hzh, hzlo, hz7⟩ := hW z hzW
      have hdiv : 7 ∣ f z := by unfold f; omega
      have hf : 1 ≤ f z ∧ f z ≤ N := by unfold f; omega
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr
        ⟨f z / 7, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.mul_div_cancel' hdiv⟩, ?_⟩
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

/-- At a new site below the midpoint, the previously chosen summands
exclude its complementary partner. -/
private theorem seven_partner {n x y : ℕ} {A : Finset ℕ} (ha : Avoids A n)
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) (hs : x + y < n / 2) :
    n - (x + y) ∉ A := by
  intro h
  have hnot : n - (x + y) ∉ ({x, y} : Finset ℕ) := by simp; omega
  have hp : ({x, y} : Finset ℕ) ⊆ A :=
    Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  apply ha (insert (n - (x + y)) {x, y})
    (Finset.mem_powerset.mpr (Finset.insert_subset h hp))
  rw [Finset.sum_insert hnot, Finset.sum_pair hne]
  omega

/-- The first site of a chain lies near n / 3, the second just below
n / 2. Assigning the midpoint itself to x accounts for its possible
absence without a separate case in the final count. -/
private theorem seven_low_high {n N : ℕ} {A E : Finset ℕ} (h60 : 60 ∣ n)
    (hlo : 20 * n ≤ 100 * N) (hhi : 100 * N ≤ 32 * n) (hn : 100000 ≤ n) (ha : Avoids A n)
    (hE : ∀ z ∈ E, z ∈ A ∧ 7 ∣ z + n ∧ 4 * n ≤ 25 * z ∧ z ≤ n / 6) :
    E.card ≤ ((Finset.Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)).card +
      (multiplesInInterval N 7 \ (A ∩ Finset.Icc 1 N)).card + 1 := by
  by_cases he : E.Nonempty
  · let x := E.min' he
    have hx : x ∈ E := E.min'_mem he
    obtain ⟨hxA, hx7, hxlo, hxhi⟩ := hE x hx
    let f (z : ℕ) := if z = x then n / 2 else if x + z ∈ A then x + (x + z) else x + z
    have hsite (z : ℕ) (hz : z ∈ E) :
        N < f z ∧ f z ≤ n / 2 ∧
          (f z ∈ A → n ≤ 2 * f z + N ∧ 7 ∣ f z + 3 * n) ∧
          (f z ∉ A → n - f z ∉ A) := by
      obtain ⟨hzA, hz7, hzlo, hzhi⟩ := hE z hz
      have hmin : x ≤ z := E.min'_le z hz
      unfold f
      split_ifs with heq hmem
      · exact ⟨by omega, le_rfl, fun _ => ⟨by omega, by omega⟩,
          fun h => by rwa [show n - n / 2 = n / 2 by omega]⟩
      · exact ⟨by omega, by omega, fun _ => ⟨by omega, by omega⟩,
          fun _ => seven_partner ha hxA hmem (by omega) (by omega)⟩
      · exact ⟨by omega, by omega, fun h => (hmem h).elim,
          fun _ => seven_partner ha hxA hzA (Ne.symm heq) (by omega)⟩
    have hinj : Set.InjOn f E := by
      intro z hz w hw heq
      obtain ⟨_, _, hzlo, hzhi⟩ := hE z hz
      obtain ⟨_, _, hwlo, hwhi⟩ := hE w hw
      have hzmin : x ≤ z := E.min'_le z hz
      have hwmin : x ≤ w := E.min'_le w hw
      unfold f at heq
      split_ifs at heq <;> omega
    let Y := E.image f
    have hcard : Y.card = E.card := Finset.card_image_of_injOn hinj
    have hempty : Y \ A ⊆ (Finset.Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A) := by
      intro y hy
      obtain ⟨hyY, hnot⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hyY
      obtain ⟨hlo, hhi, _, hmiss⟩ := hsite z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hnot, hmiss hnot⟩
    have hsel : (Y ∩ A).card ≤ (multiplesInInterval N 7 \ (A ∩ Finset.Icc 1 N)).card + 1 := by
      apply seven_selected ha
      intro y hy
      obtain ⟨hyY, hyA⟩ := Finset.mem_inter.mp hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hyY
      obtain ⟨hlo, hhi, hsel, _⟩ := hsite z hz
      exact ⟨hyA, hlo, hhi, hsel hyA⟩
    have := Finset.card_le_card hempty
    have := Finset.card_sdiff_add_card_inter Y A
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

/-- The mixed prefix and complementary pairs permit only one extra
element above the strict ramp count. -/
theorem third_join_seven_upper_high {n N : ℕ} {A : Finset ℕ} (h60 : 60 ∣ n) (_h7 : ¬ 7 ∣ n)
    (hlo : 20 * n ≤ 100 * N) (hhi : 100 * N ≤ 32 * n) (hn : 100000 ≤ n)
    (hA : A ⊆ Finset.Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hclass : ∀ x ∈ A ∩ Finset.Icc 1 N, 7 ∣ x ∨ (7 ∣ x + n ∧ 4 * n ≤ 25 * x)) :
    A.card ≤ n / 2 - N + (N / 7 + ((N + n) / 7 - n / 6)) + 1 := by
  let C := A ∩ Finset.Icc 1 N
  let E := (C.filter (fun x => ¬ 7 ∣ x)).filter (· ≤ n / 6)
  have hE : ∀ x ∈ E, x ∈ A ∧ 7 ∣ x + n ∧ 4 * n ≤ 25 * x ∧ x ≤ n / 6 := by
    intro x hx
    obtain ⟨hxT, htop⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxC, hx7⟩ := Finset.mem_filter.mp hxT
    obtain ⟨hdiv, hlo⟩ := (hclass x hxC).resolve_left hx7
    exact ⟨(Finset.mem_inter.mp hxC).1, hdiv, hlo, htop⟩
  have hlow := seven_low_high h60 hlo hhi hn ha hE
  have hcount : C.card + (multiplesInInterval N 7 \ C).card ≤
      N / 7 + ((N + n) / 7 - (n / 6 + n) / 7) + E.card :=
    seven_accounting_at (n / 6) Finset.inter_subset_right
      fun x hx => (hclass x hx).imp_right And.left
  have hpairs := outer_pairs (N := N) (by omega) hA ha
  have hfloor : (n / 6 + n) / 7 = n / 6 := by omega
  unfold C at hcount
  omega

/-- The complementary ramp bound below the join. -/
theorem seven_upper_high {n N : ℕ} {A : Finset ℕ} (h60 : 60 ∣ n) (_h7 : ¬ 7 ∣ n)
    (hlo : 20 * n ≤ 100 * N) (hhi : 100 * N ≤ 31 * n) (hn : 100000 ≤ n)
    (hA : A ⊆ Finset.Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hclass : ∀ x ∈ A ∩ Finset.Icc 1 N, 7 ∣ x ∨ (7 ∣ x + n ∧ 4 * n ≤ 25 * x)) :
    A.card ≤ n / 2 - N + (N / 7 + ((N + n) / 7 - n / 6)) + 1 :=
  third_join_seven_upper_high h60 _h7 hlo (by omega) hn hA ha hclass

end Erdos361.Reciprocal
