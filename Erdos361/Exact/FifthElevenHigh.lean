module

public import Erdos361.Exact.FifthElevenAccounting
import Erdos361.Exact.OuterPairs

/-!
# Complementary upper bound for the ramp modulo eleven

Starting from a low nonmultiple z, add the smallest such term x
up to four times. Each chain either encounters an empty pair or ends
at a selected site near the midpoint. Distinct selected sites give
different holes in the progression of multiples.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Each selected index after the first forces a different missing
multiple in the prefix. -/
private theorem eleven_selected {n N : ℕ} {A W : Finset ℕ} (ha : Avoids A n)
    (hW : ∀ y ∈ W, y ∈ A ∧ N < y ∧ y ≤ n / 2 ∧ n ≤ 2 * y + N ∧ 11 ∣ y + 5 * n) :
    W.card ≤ (multiplesInInterval N 11 \ (A ∩ Finset.Icc 1 N)).card + 1 := by
  by_cases hw : W.Nonempty
  · obtain ⟨y, hy⟩ := hw
    obtain ⟨hyA, hyN, hyh, hylo, hy11⟩ := hW y hy
    let f (z : ℕ) := n - (y + z)
    have hmaps : Set.MapsTo f (W.erase y)
        (multiplesInInterval N 11 \ (A ∩ Finset.Icc 1 N) : Finset ℕ) := by
      intro z hz
      obtain ⟨hne, hzW⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzA, hzN, hzh, hzlo, hz11⟩ := hW z hzW
      have hdiv : 11 ∣ f z := by unfold f; omega
      have hf : 1 ≤ f z ∧ f z ≤ N := by unfold f; omega
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr
        ⟨f z / 11, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.mul_div_cancel' hdiv⟩, ?_⟩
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
private theorem eleven_partner {n x y : ℕ} {A : Finset ℕ} (ha : Avoids A n)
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

/-- Assign the midpoint to x and follow the other chains to the first
missing site or the fourth step. The four levels are disjoint. -/
private theorem eleven_low_high {n N : ℕ} {A E : Finset ℕ} (hd : 420 ∣ n)
    (hn : 100000000 ≤ n) (hl : n / 6 + 1000 ≤ N) (hu : 5 * N + 1000 ≤ n) (ha : Avoids A n)
    (hE : ∀ z ∈ E, z ∈ A ∧ 11 ∣ z + n ∧ 19 * n ≤ 200 * z ∧ N < 2 * z ∧ z ≤ n / 10) :
    E.card ≤ ((Finset.Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)).card +
      (multiplesInInterval N 11 \ (A ∩ Finset.Icc 1 N)).card + 1 := by
  by_cases he : E.Nonempty
  · let x := E.min' he
    have hx : x ∈ E := E.min'_mem he
    obtain ⟨hxA, hx11, hxlo, hxN, hxhi⟩ := hE x hx
    let f (z : ℕ) :=
      if z = x then n / 2
      else if x + z ∉ A then x + z
      else if 2 * x + z ∉ A then 2 * x + z
      else if 3 * x + z ∉ A then 3 * x + z
      else 4 * x + z
    have hsite (z : ℕ) (hz : z ∈ E) :
        N < f z ∧ f z ≤ n / 2 ∧
          (f z ∈ A → n ≤ 2 * f z + N ∧ 11 ∣ f z + 5 * n) ∧
          (f z ∉ A → n - f z ∉ A) := by
      obtain ⟨hzA, hz11, hzlo, _, hzhi⟩ := hE z hz
      have hmin : x ≤ z := E.min'_le z hz
      unfold f
      split_ifs with heq h1 h2 h3
      · exact ⟨by omega, le_rfl, fun _ => ⟨by omega, by omega⟩,
          fun h => by rwa [show n - n / 2 = n / 2 by omega]⟩
      · refine ⟨by omega, by omega, fun _ => ⟨by omega, by omega⟩, fun _ => ?_⟩
        rw [show 4 * x + z = x + (3 * x + z) by omega]
        exact eleven_partner ha hxA h3 (by omega) (by omega)
      · refine ⟨by omega, by omega, fun h => (h3 h).elim, fun _ => ?_⟩
        rw [show 3 * x + z = x + (2 * x + z) by omega]
        exact eleven_partner ha hxA h2 (by omega) (by omega)
      · refine ⟨by omega, by omega, fun h => (h2 h).elim, fun _ => ?_⟩
        rw [show 2 * x + z = x + (x + z) by omega]
        exact eleven_partner ha hxA h1 (by omega) (by omega)
      · exact ⟨by omega, by omega, fun h => (h1 h).elim,
          fun _ => eleven_partner ha hxA hzA (Ne.symm heq) (by omega)⟩
    have hshape (z : ℕ) (hz : z ∈ E) :
        (z = x ∧ f z = n / 2) ∨ (x < z ∧ f z < n / 2 ∧ f z % x = z - x) := by
      have hzhi := (hE z hz).2.2.2.2
      have hmin : x ≤ z := E.min'_le z hz
      have hmod : z % x = z - x := by
        rw [Nat.mod_eq_sub_mod hmin, Nat.mod_eq_of_lt (by omega)]
      unfold f
      split_ifs with heq
      · exact Or.inl ⟨heq, rfl⟩
      all_goals
        refine Or.inr ⟨by omega, by omega, ?_⟩
        simp only [show 4 * x + z = x + (3 * x + z) by omega,
          show 3 * x + z = x + (2 * x + z) by omega,
          show 2 * x + z = x + (x + z) by omega, Nat.add_mod_left, hmod]
    have hinj : Set.InjOn f E := by
      intro z hz w hw heq
      have hmod := congrArg (· % x) heq
      have := hshape z hz
      have := hshape w hw
      omega
    let Y := E.image f
    have hcard : Y.card = E.card := Finset.card_image_of_injOn hinj
    have hempty : Y \ A ⊆ (Finset.Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A) := by
      intro y hy
      obtain ⟨hyY, hnot⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hyY
      obtain ⟨hlo, hhi, _, hmiss⟩ := hsite z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hnot, hmiss hnot⟩
    have hsel : (Y ∩ A).card ≤ (multiplesInInterval N 11 \ (A ∩ Finset.Icc 1 N)).card + 1 := by
      apply eleven_selected ha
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
theorem fifth_eleven_upper_high {n N : ℕ} {A : Finset ℕ} (hd : 420 ∣ n) (_hp : ¬ 11 ∣ n)
    (hn : 100000000 ≤ n) (hl : n / 6 + 1000 ≤ N) (hu : 5 * N + 1000 ≤ n)
    (hA : A ⊆ Finset.Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hclass : ∀ x ∈ A ∩ Finset.Icc 1 N, 11 ∣ x ∨ (11 ∣ x + n ∧ 19 * n ≤ 200 * x ∧ N < 2 * x)) :
    A.card ≤ n / 2 - N + (N / 11 + ((N + n) / 11 - n / 10)) + 1 := by
  let C := A ∩ Finset.Icc 1 N
  let E := (C.filter (fun x => ¬ 11 ∣ x)).filter (· ≤ n / 10)
  have hE : ∀ x ∈ E, x ∈ A ∧ 11 ∣ x + n ∧ 19 * n ≤ 200 * x ∧ N < 2 * x ∧ x ≤ n / 10 := by
    intro x hx
    obtain ⟨hxT, htop⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxC, hx11⟩ := Finset.mem_filter.mp hxT
    obtain ⟨hdiv, hlo, hxN⟩ := (hclass x hxC).resolve_left hx11
    exact ⟨(Finset.mem_inter.mp hxC).1, hdiv, hlo, hxN, htop⟩
  have hlow := eleven_low_high hd hn hl hu ha hE
  have hcount : C.card + (multiplesInInterval N 11 \ C).card ≤
      N / 11 + ((N + n) / 11 - (n / 10 + n) / 11) + E.card :=
    fifth_eleven_accounting_at (n / 10) Finset.inter_subset_right
      fun x hx => (hclass x hx).imp_right And.left
  have hpairs := outer_pairs (N := N) (by omega) hA ha
  have hfloor : (n / 10 + n) / 11 = n / 10 := by omega
  unfold C at hcount
  omega

end Erdos361.Reciprocal
