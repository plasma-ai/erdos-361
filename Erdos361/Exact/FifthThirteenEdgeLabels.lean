module

public import Erdos361.Exact.FifthThirteenDefs
import Erdos361.UpperBound.Outer.Counting
import Mathlib.Data.Nat.Prime.Basic

/-! # Labels and coverage for the ramp modulo thirteen -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Every term has a label between zero and twelve. -/
theorem fifth_thirteen_label {v : ℕ} (h13 : ¬ 13 ∣ 12 * v) (x : ℕ) :
    ∃ j : ℕ, j ≤ 12 ∧ x ≡ j * v [MOD 13] := by
  have hv : ¬ 13 ∣ v := fun h => h13 (dvd_mul_of_dvd_right h 12)
  have hcop := ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 13)).mpr hv).symm
  have hd : Nat.gcd v 13 ∣ x := by rw [hcop.gcd_eq_one]; exact one_dvd _
  obtain ⟨j, hj⟩ := exists_mul_modEq_of_gcd_dvd (by decide : 0 < 13) hd
  exact ⟨j % 13, Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)),
    hj.symm.trans ((Nat.mod_modEq j 13).mul_right v).symm⟩

/-- The labels are unique since v is coprime to thirteen. -/
theorem fifth_thirteen_unique {v i j : ℕ} (h13 : ¬ 13 ∣ 12 * v)
    (hi : i ≤ 12) (hj : j ≤ 12) (heq : i * v ≡ j * v [MOD 13]) : i = j := by
  have hv : ¬ 13 ∣ v := fun h => h13 (dvd_mul_of_dvd_right h 12)
  have hcop := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 13)).mpr hv
  exact (Nat.ModEq.cancel_right_of_coprime hcop.gcd_eq_one heq).eq_of_lt_of_lt (by omega) (by omega)

/-- The lower edge of class K + 1 lies beyond the endpoint. -/
theorem fifth_thirteen_coverage {A : Finset ℕ} {v K M g : ℕ} (h13 : ¬ 13 ∣ 12 * v)
    (hA : A ⊆ Finset.Icc 1 M) (hgap : M + g / 1000 < (K + 1) * v)
    (hedge : ∀ y ∈ A, ∀ l : ℕ, l ≤ 12 → y ≡ l * v [MOD 13] → l * v ≤ y + g / 1000) :
    ∀ x ∈ A, ∃ j : ℕ, j ≤ K ∧ x ≡ j * v [MOD 13] := by
  intro x hx
  obtain ⟨j, hj, hmod⟩ := fifth_thirteen_label h13 x
  refine ⟨j, ?_, hmod⟩
  by_contra! h
  have hle := Nat.mul_le_mul_right v (show K + 1 ≤ j from h)
  have := hedge x hx j hj hmod
  have := (Finset.mem_Icc.mp (hA hx)).2
  omega

end Erdos361.Reciprocal
