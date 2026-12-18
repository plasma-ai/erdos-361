module

public import Erdos361.Statement
public import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

namespace Erdos361.Reciprocal

theorem two_le_leastNondivisor (n : ℕ) : 2 ≤ leastNondivisor n :=
  (Nat.find_spec (exists_nondivisor n)).1

theorem leastNondivisor_not_dvd {n : ℕ} (hn : 0 < n) : ¬ leastNondivisor n ∣ n :=
  (Nat.find_spec (exists_nondivisor n)).2.resolve_left hn.ne'

theorem dvd_of_lt_leastNondivisor {d n : ℕ} (hd : 0 < d) (h : d < leastNondivisor n) : d ∣ n := by
  by_cases h₁ : d = 1
  · simp [h₁]
  · by_contra hnd
    exact Nat.find_min (exists_nondivisor n) h ⟨by omega, Or.inr hnd⟩

/-- The maximum cardinality for the integer endpoint `E`. -/
noncomputable def intervalMaximumSize (E n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 E).powerset.filter (fun A => Avoids A n)).sup Finset.card

theorem strictMaximumSize_eq_intervalMaximumSize (k n : ℕ) :
    strictMaximumSize k n = intervalMaximumSize ((n - 1) / k) n :=
  rfl

theorem mem_strictInterval {k n m : ℕ} (hk : 0 < k) :
    m ∈ Finset.Icc 1 ((n - 1) / k) ↔ 0 < m ∧ m * k < n := by
  rw [Finset.mem_Icc, Nat.le_div_iff_mul_le hk]
  constructor
  · rintro ⟨hm, hmul⟩
    have : 0 < m * k := Nat.mul_pos (by omega) hk
    exact ⟨by omega, by omega⟩
  · rintro ⟨hm, hmul⟩
    exact ⟨by omega, by omega⟩

theorem reciprocal_floor (k n : ℕ) : ⌊(1 / (k : ℚ)) * (n : ℚ)⌋₊ = n / k := by
  rw [one_div, mul_comm, ← div_eq_mul_inv, Nat.floor_div_eq_div]

theorem maximumSize_eq_intervalMaximumSize (k n : ℕ) :
    maximumSize (1 / (k : ℚ)) n = intervalMaximumSize (n / k) n := by
  classical
  unfold maximumSize intervalMaximumSize
  rw [reciprocal_floor]

theorem le_intervalMaximumSize {E n : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 E) (havoid : Avoids A n) : A.card ≤ intervalMaximumSize E n := by
  classical
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, havoid⟩)

theorem intervalMaximumSize_le {E n bound : ℕ}
    (h : ∀ A ⊆ Finset.Icc 1 E, Avoids A n → A.card ≤ bound) : intervalMaximumSize E n ≤ bound := by
  classical
  apply Finset.sup_le
  intro A hA
  obtain ⟨hsub, havoid⟩ := Finset.mem_filter.mp hA
  exact h A (Finset.mem_powerset.mp hsub) havoid

end Erdos361.Reciprocal
