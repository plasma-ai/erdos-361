module

public import Erdos361.Reciprocal.Definitions

/-!
# Empty pairs forced by two offset chains

Adding t to each chosen site reduces the remaining number of copies
of t by two. When two copies remain, the next sites are complementary.
When one remains, the two sites and t already sum to the target.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A sum of two distinct chosen sites forbids its larger complement. -/
theorem band_high_three {A : Finset ℕ} {n t a b : ℕ} (ha : Avoids A n) (ht : t ∈ A)
    (ha' : a ∈ A) (hta : t < a) (hab : a < b) (hs : a + t + b = n) : b ∉ A := by
  intro hb
  apply ha (insert t {a, b}) (Finset.mem_powerset.mpr
    (Finset.insert_subset ht (Finset.insert_subset ha' (Finset.singleton_subset_iff.mpr hb))))
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_pair hab.ne]
  omega

/-- A pair of chosen sites less than t apart forces an empty pair
in one of their two residue classes modulo t. -/
theorem band_high_middle_chain {A : Finset ℕ} {n h t y z l : ℕ}
    (ha : Avoids A n) (heven : n = 2 * h) (ht : t ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hty : t < y) (hyz : y < z) (hgap : z < y + t) (hsum : y + z + l * t = n) :
    ∃ x : ℕ, y + t ≤ x ∧ x < h ∧ x ∉ A ∧ n - x ∉ A ∧
      (x % t = y % t ∨ x % t = z % t) := by
  induction l using Nat.strongRecOn generalizing y z with
  | ind l ih =>
    match l with
    | 0 =>
      rw [Nat.zero_mul, Nat.add_zero] at hsum
      apply False.elim
      apply ha {y, z} (Finset.mem_powerset.mpr
        (Finset.insert_subset hy (Finset.singleton_subset_iff.mpr hz)))
      rwa [Finset.sum_pair hyz.ne]
    | 1 =>
      rw [Nat.one_mul] at hsum
      exact (band_high_three ha ht hy hty hyz (by omega) hz).elim
    | m + 2 =>
      rw [Nat.succ_mul, Nat.succ_mul] at hsum
      have hleft : n - (y + t) ∉ A := band_high_three ha ht hy hty (by omega) (by omega)
      have hright : n - (z + t) ∉ A := band_high_three ha ht hz (by omega) (by omega) (by omega)
      by_cases hy' : y + t ∈ A
      · have hm : 0 < m := by
          by_contra! h
          rw [show m = 0 by omega, Nat.zero_mul] at hsum
          exact hright (by rwa [show n - (z + t) = y + t by omega])
        have := Nat.le_mul_of_pos_left t hm
        by_cases hz' : z + t ∈ A
        · obtain ⟨x, hx, hx', hxa, hxb, hr⟩ :=
            ih m (by omega) hy' hz' (by omega) (by omega) (by omega) (by omega)
          rw [Nat.add_mod_right, Nat.add_mod_right] at hr
          exact ⟨x, by omega, hx', hxa, hxb, hr⟩
        · exact ⟨z + t, by omega, by omega, hz', hright, Or.inr (Nat.add_mod_right _ _)⟩
      · exact ⟨y + t, le_rfl, by omega, hy', hleft, Or.inl (Nat.add_mod_right _ _)⟩

/-- If the two initial offsets coincide, adding t repeatedly reaches h.
The first omitted site, possibly h itself, gives an empty pair. -/
theorem band_high_single_chain {A : Finset ℕ} {n h t y l : ℕ}
    (ha : Avoids A n) (heven : n = 2 * h) (ht : t ∈ A) (hy : y ∈ A)
    (htpos : 0 < t) (hty : t < y) (hsum : y + (l + 1) * t = h) :
    ∃ x : ℕ, y + t ≤ x ∧ x ≤ h ∧ x ∉ A ∧ n - x ∉ A := by
  induction l generalizing y with
  | zero =>
    rw [Nat.one_mul] at hsum
    have hh : h ∉ A := band_high_three ha ht hy hty (by omega) (by omega)
    exact ⟨h, by omega, le_rfl, hh, by rwa [show n - h = h by omega]⟩
  | succ l ih =>
    rw [Nat.succ_mul] at hsum
    by_cases h : y + t ∈ A
    · obtain ⟨x, hlo, hhi, hx, hx'⟩ := ih h (by omega) (by omega)
      exact ⟨x, by omega, hhi, hx, hx'⟩
    · exact ⟨y + t, le_rfl, by omega, h, band_high_three ha ht hy hty (by omega) (by omega)⟩

end Erdos361.Reciprocal
