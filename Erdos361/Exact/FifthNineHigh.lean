module

public import Erdos361.Exact.FifthNineAccounting
import Erdos361.Exact.OuterPairs

/-!
# Complementary upper bound for the tie modulo nine

Starting from a low nonmultiple z, add the smallest such term x
once or twice. Each chain either encounters an empty pair or ends
at a selected site near the midpoint. Distinct selected sites give
different holes in the progression of multiples.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Each selected index after the first forces a different missing
multiple in the prefix. -/
private theorem nine_selected {n N : ℕ} {A W : Finset ℕ} (ha : Avoids A n)
    (hW : ∀ y ∈ W, y ∈ A ∧ N < y ∧ y ≤ n / 2 ∧ n ≤ 2 * y + N ∧ 9 ∣ y + 4 * n) :
    W.card ≤ (multiplesInInterval N 9 \ (A ∩ Finset.Icc 1 N)).card + 1 := by
  by_cases hw : W.Nonempty
  · obtain ⟨y, hy⟩ := hw
    obtain ⟨hyA, hyN, hyh, hylo, hy9⟩ := hW y hy
    let f (z : ℕ) := n - (y + z)
    have hmaps : Set.MapsTo f (W.erase y)
        (multiplesInInterval N 9 \ (A ∩ Finset.Icc 1 N) : Finset ℕ) := by
      intro z hz
      obtain ⟨hne, hzW⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzA, hzN, hzh, hzlo, hz9⟩ := hW z hzW
      have hdiv : 9 ∣ f z := by unfold f; omega
      have hf : 1 ≤ f z ∧ f z ≤ N := by unfold f; omega
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr
        ⟨f z / 9, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.mul_div_cancel' hdiv⟩, ?_⟩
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
private theorem nine_partner {n x y : ℕ} {A : Finset ℕ} (ha : Avoids A n)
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
private theorem nine_low_high {n N u : ℕ} {A E : Finset ℕ} (hd : 420 ∣ n)
    (hn : 100000000 ≤ n) (hN : N = 8 * (n / 42) - 1)
    (hu : n ≡ 6 * u [MOD 9]) (ha : Avoids A n)
    (hE : ∀ z ∈ E, z ∈ A ∧ z ≡ u [MOD 9] ∧ 4 * n ≤ 25 * z ∧ z ≤ n / 6) :
    E.card ≤ ((Finset.Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)).card +
      (multiplesInInterval N 9 \ (A ∩ Finset.Icc 1 N)).card + 1 := by
  by_cases he : E.Nonempty
  · let x := E.min' he
    have hx : x ∈ E := E.min'_mem he
    obtain ⟨hxA, hx9, hxlo, hxhi⟩ := hE x hx
    let f (z : ℕ) := if z = x then n / 2 else if x + z ∈ A then x + (x + z) else x + z
    have hsite (z : ℕ) (hz : z ∈ E) :
        N < f z ∧ f z ≤ n / 2 ∧
          (f z ∈ A → n ≤ 2 * f z + N ∧ 9 ∣ f z + 4 * n) ∧
          (f z ∉ A → n - f z ∉ A) := by
      obtain ⟨hzA, hz9, hzlo, hzhi⟩ := hE z hz
      change n % 9 = (6 * u) % 9 at hu
      change x % 9 = u % 9 at hx9
      change z % 9 = u % 9 at hz9
      have hmin : x ≤ z := E.min'_le z hz
      unfold f
      split_ifs with heq hmem
      · exact ⟨by omega, le_rfl, fun _ => ⟨by omega, by omega⟩,
          fun h => by rwa [show n - n / 2 = n / 2 by omega]⟩
      · exact ⟨by omega, by omega, fun _ => ⟨by omega, by omega⟩,
          fun _ => nine_partner ha hxA hmem (by omega) (by omega)⟩
      · exact ⟨by omega, by omega, fun h => (hmem h).elim,
          fun _ => nine_partner ha hxA hzA (Ne.symm heq) (by omega)⟩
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
    have hsel : (Y ∩ A).card ≤ (multiplesInInterval N 9 \ (A ∩ Finset.Icc 1 N)).card + 1 := by
      apply nine_selected ha
      intro y hy
      obtain ⟨hyY, hyA⟩ := Finset.mem_inter.mp hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hyY
      obtain ⟨hlo, hhi, hsel, _⟩ := hsite z hz
      exact ⟨hyA, hlo, hhi, hsel hyA⟩
    have := Finset.card_le_card hempty
    have := Finset.card_sdiff_add_card_inter Y A
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

/-- For the tie at 4/21 the prefix and complementary pairs permit
only one extra element above the strict count. -/
theorem fifth_nine_upper_high {n N u : ℕ} {A : Finset ℕ} (hd : 420 ∣ n) (_h9 : ¬ 9 ∣ n)
    (hn : 100000000 ≤ n) (hN : N = 8 * (n / 42) - 1) (hu : n ≡ 6 * u [MOD 9])
    (hA : A ⊆ Finset.Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hclass : ∀ x ∈ A ∩ Finset.Icc 1 N, 9 ∣ x ∨ (x ≡ u [MOD 9] ∧ 4 * n ≤ 25 * x)) :
    A.card ≤ n / 2 - N + n / 42 + 1 := by
  let C := A ∩ Finset.Icc 1 N
  let E := C.filter (fun x => ¬ 9 ∣ x ∧ x ≤ n / 6)
  have hE : ∀ x ∈ E, x ∈ A ∧ x ≡ u [MOD 9] ∧ 4 * n ≤ 25 * x ∧ x ≤ n / 6 := by
    intro x hx
    obtain ⟨hxC, hx9, htop⟩ := Finset.mem_filter.mp hx
    obtain ⟨hdiv, hlo⟩ := (hclass x hxC).resolve_left hx9
    exact ⟨(Finset.mem_inter.mp hxC).1, hdiv, hlo, htop⟩
  have hlow := nine_low_high hd hn hN hu ha hE
  have hcount : C.card + (multiplesInInterval N 9 \ C).card ≤ n / 42 + E.card :=
    fifth_nine_accounting (u := u) Finset.inter_subset_right (Or.inr hN) hd
      fun x hx => (hclass x hx).imp_right And.left
  have hpairs := outer_pairs (N := N) (by omega) hA ha
  unfold C at hcount
  omega

end Erdos361.Reciprocal
