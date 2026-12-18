module

public import Erdos361.Definitions

public section

namespace Erdos361

private theorem exists_nat_eq_mul_of_den_dvd {q : ℚ} (hq : 0 ≤ q) {D : ℕ}
    (hd : q.den ∣ D) : ∃ i : ℕ, (i : ℚ) = q * D := by
  obtain ⟨k, rfl⟩ := hd
  have hnum : (q.num.toNat : ℚ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  refine ⟨q.num.toNat * k, ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, hnum, ← mul_assoc, ← (div_eq_iff hden).mp q.num_div_den]

/-- A fine equal-spaced partition can put both rational cutoffs and the
midpoint on its grid. The mesh is less than `1/(2K)` for positive `K`. -/
theorem exists_arc_grid {a c : ℚ} (ha : 0 ≤ a) (hc : 0 ≤ c) (K : ℕ) :
    ∃ D i j : ℕ, 2 * K < D ∧ 2 ∣ D ∧ (i : ℚ) = a * D ∧ (j : ℚ) = c * D := by
  let D := (2 * (K + 1) * a.den) * c.den
  have hsize : 2 * K < D :=
    (show 2 * K < 2 * (K + 1) by omega).trans_le
      ((Nat.le_mul_of_pos_right _ a.den_pos).trans (Nat.le_mul_of_pos_right _ c.den_pos))
  have hd2 : 2 ∣ D :=
    ((dvd_mul_right 2 (K + 1)).trans (dvd_mul_right _ a.den)).trans (dvd_mul_right _ c.den)
  have hda : a.den ∣ D := (Nat.dvd_mul_left _ _).trans (dvd_mul_right _ c.den)
  obtain ⟨i, hi⟩ := exists_nat_eq_mul_of_den_dvd ha hda
  obtain ⟨j, hj⟩ := exists_nat_eq_mul_of_den_dvd hc (Nat.dvd_mul_left c.den (2 * (K + 1) * a.den))
  exact ⟨D, i, j, hsize, hd2, hi, hj⟩

/-- Reflection in `n/2` sends the open grid cell numbered `i` to its partner
numbered `D - 1 - i`. Multiplying the endpoints by `n` avoids division. -/
theorem reflected_arc_cell {D n i x : ℕ} (hi : i < D) (hx : x ≤ n)
    (hl : i * n < D * x) (hr : D * x < (i + 1) * n) :
    (D - 1 - i) * n < D * (n - x) ∧ D * (n - x) < (D - 1 - i + 1) * n := by
  have hu : D - 1 - i + 1 = D - i := by omega
  have he : D - 1 - i = D - (i + 1) := by omega
  have hcap : (i + 1) * n ≤ D * n := Nat.mul_le_mul_right _ hi
  have hxn : D * x ≤ D * n := Nat.mul_le_mul_left _ hx
  rw [hu, he, Nat.sub_mul, Nat.sub_mul, Nat.mul_sub_left_distrib]
  omega

/-- With the midpoint on the grid, reflection pairs distinct open cells. -/
theorem reflected_arc_index_ne {D i : ℕ} (heven : 2 ∣ D) (hi : i < D) :
    D - 1 - i ≠ i := by
  obtain ⟨d, rfl⟩ := heven
  omega

end Erdos361
