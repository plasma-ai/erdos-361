module

public import Erdos361.Exact.OuterPrimeAccounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Chains from the first sites of the nonzero progression -/

@[expose] public section

namespace Erdos361.Reciprocal.OuterPrime

variable {p n N t m a : ℕ} {A : Finset ℕ} (D : Data p n N t m a)

include D in
/-- Each selected index after the first forces a different missing
multiple in the prefix. -/
theorem selected {W : Finset ℕ} (ha : Avoids A n)
    (hW : ∀ y ∈ W, y ∈ A ∧ N < y ∧ y ≤ n / 2 ∧ n ≤ 2 * y + N ∧ p ∣ y + t * n) :
    W.card ≤ (multiplesInInterval N p \ (A ∩ Finset.Icc 1 N)).card + 1 := by
  by_cases hw : W.Nonempty
  · obtain ⟨y, hy⟩ := hw
    obtain ⟨hyA, hyN, hyh, hylo, hyp⟩ := hW y hy
    let f (z : ℕ) := n - (y + z)
    have hmaps : Set.MapsTo f (W.erase y)
        (multiplesInInterval N p \ (A ∩ Finset.Icc 1 N) : Finset ℕ) := by
      intro z hz
      obtain ⟨hne, hzW⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzA, hzN, hzh, hzlo, hzp⟩ := hW z hzW
      have hdiv : p ∣ f z := by
        apply deficit_dvd D
        rw [Nat.mul_assoc, two_mul, add_add_add_comm]
        exact dvd_add hyp hzp
      have hf : 1 ≤ f z ∧ f z ≤ N := by unfold f; omega
      refine Finset.mem_sdiff.mpr ⟨mem_multiples D.prime.pos (Finset.mem_Icc.mpr hf) hdiv, ?_⟩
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
private theorem partner {n x y : ℕ} {A : Finset ℕ} (ha : Avoids A n)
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

/-- Follow the chain until the first missing member or its last step. -/
private theorem follow {x z : ℕ} (ha : Avoids A n) (hx : x ∈ A) (hz : z ∈ A)
    (hxz : x < z) (k : ℕ) (hhi : z + k * x < n / 2) :
    ∃ i ≤ k, (z + i * x ∈ A → i = k) ∧
      (z + i * x ∉ A → 0 < i ∧ n - (z + i * x) ∉ A) := by
  induction k with
  | zero =>
    refine ⟨0, le_rfl, fun _ => rfl, ?_⟩
    simp [hz]
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc] at hhi
    obtain ⟨i, hi, hsel, hmiss⟩ := ih (by omega)
    by_cases h : z + i * x ∈ A
    · obtain rfl := hsel h
      refine ⟨i + 1, le_rfl, fun _ => rfl, fun _ => ⟨by omega, ?_⟩⟩
      rw [Nat.succ_mul, ← add_assoc]
      exact partner ha h hx (by omega) hhi
    · exact ⟨i, by omega, fun h' => (h h').elim, hmiss⟩

include D

/-- The last chain entry stays strictly below the midpoint, even
when the starting site is half a step above the threshold. -/
private theorem last_lt {x z : ℕ} (hxz : x < z) (hx : p ∣ x + n) (hz : p ∣ z + n)
    (hzhi : z + n ≤ p * (m + a)) : z + (t - 1) * x < n / 2 := by
  have hd : p ∣ z - x := by
    rw [← Nat.add_sub_add_right z n x]
    exact Nat.dvd_sub hz hx
  have hstep := Nat.le_of_dvd (Nat.sub_pos_of_lt hxz) hd
  have ht := D.large
  have hp := D.odd
  have ha := D.bit
  have htop : z ≤ m + t + 1 := by
    nlinarith only [D.shift, hzhi, congrArg (· * a) hp, Nat.mul_le_mul_left t ha, ha]
  have hxlo : x + t ≤ m := by omega
  have hh := Nat.mul_le_mul_left (t - 1) hxlo
  have h1 : t - 1 + 1 = t := by omega
  have h2 : t * m ≤ n / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    nlinarith only [D.target, Nat.zero_le (t * a)]
  nlinarith only [hh, htop, h2, congrArg (· * m) h1, congrArg (· * t) h1,
    Nat.mul_le_mul_left t ht, ht]

theorem chain {x z : ℕ} (ha : Avoids A n) (hx : x ∈ A) (hz : z ∈ A)
    (hxz : x < z) (hxN : N < 2 * x) (hlo : n ≤ 2 * t * x + N)
    (hxp : p ∣ x + n) (hzp : p ∣ z + n) (hzhi : z + n ≤ p * (m + a)) :
    ∃ y : ℕ, (∃ i, y = z + i * x) ∧ N < y ∧ y < n / 2 ∧
      (y ∈ A → n ≤ 2 * y + N ∧ p ∣ y + t * n) ∧ (y ∉ A → n - y ∉ A) := by
  have hhi := last_lt D hxz hxp hzp hzhi
  obtain ⟨i, hi, hs, hm⟩ := follow ha hx hz hxz _ hhi
  have ht := D.large
  have hip : 1 ≤ i := by
    by_cases h : z + i * x ∈ A
    · have := hs h
      omega
    · exact (hm h).1
  have := Nat.mul_le_mul_right x hip
  have := Nat.mul_le_mul_right x hi
  refine ⟨z + i * x, ⟨i, rfl⟩, by omega, by omega, ?_, fun h => (hm h).2⟩
  intro h
  have he : i + 1 = t := by have := hs h; omega
  constructor
  · rw [← he, mul_assoc, Nat.succ_mul i x] at hlo
    omega
  · rw [← he, Nat.succ_mul, add_comm (i * n), add_add_add_comm, ← Nat.mul_add]
    exact dvd_add hzp (dvd_mul_of_dvd_right hxp i)

end Erdos361.Reciprocal.OuterPrime
