module

public import Erdos361.UpperBound.Shared.Basic
public import Erdos361.Reciprocal.Definitions
public import Mathlib.Algebra.GCDMonoid.Finset
import Erdos361.UpperBound.Outer.Counting

/-!
# Selecting the first member of the second class

A prefix of gcd one cannot lie entirely in the zero class. Its other class
must be a unit, so the sum of two copies lies in neither class. This forces
the first nonmultiple past the midpoint of the prefix.
-/

@[expose] public section

open scoped Classical

namespace Erdos361.Reciprocal

/-- A two-class prefix admits a unit representative X and a positive multiplier
h below d reaching the target residue. Packing both classes also bounds d. -/
theorem rigid_two_select {S : AddSubmonoid ℕ} {n k d u : ℕ}
    (hk : 2 ≤ k) (hq : k < leastNondivisor n) (hdx : d ∣ leastPositive S)
    (hx : 0 < leastPositive S) (hdn : ¬ d ∣ n)
    (htwo : ∀ m ∈ S, m ≤ n / k → d ∣ m ∨ m ≡ u [MOD d])
    (hgcd : ((Finset.Icc 1 (n / k)).filter (· ∈ S)).gcd id = 1) :
    k < d ∧ d * semigroupPrefixCard S (n / k) ≤ 2 * (n / k) + d ∧
      ∃ X h : ℕ, X ∈ S ∧ 0 < X ∧ X ≤ n / k ∧ n / k < 2 * X ∧ Nat.Coprime X d ∧
        (∀ m ∈ S, 0 < m → m ≤ n / k → ¬ d ∣ m → X ≤ m ∧ m ≡ X [MOD d]) ∧
        1 ≤ h ∧ h < d ∧ h * X ≡ n [MOD d] := by
  have hd := Nat.pos_of_dvd_of_pos hdx hx
  have hkd : k < d := by
    by_contra! hle
    exact hdn (dvd_of_lt_leastNondivisor hd (hle.trans_lt hq))
  let A := (Finset.Icc 1 (n / k)).filter (· ∈ S)
  let B := A.filter fun m => ¬ d ∣ m
  have hB : B.Nonempty := by
    by_contra he
    have hdA : d ∣ A.gcd id := Finset.dvd_gcd fun m hm => by
      by_contra h
      exact he ⟨m, Finset.mem_filter.mpr ⟨hm, h⟩⟩
    rw [show A.gcd id = 1 from hgcd] at hdA
    have := Nat.eq_one_of_dvd_one hdA
    omega
  let X := B.min' hB
  obtain ⟨hXA, hdX⟩ := Finset.mem_filter.mp (B.min'_mem hB)
  obtain ⟨hXI, hXS⟩ := Finset.mem_filter.mp hXA
  obtain ⟨hX0, hXE⟩ := Finset.mem_Icc.mp hXI
  have hXu := (htwo X hXS hXE).resolve_left hdX
  have hclass (m : ℕ) (hm : m ∈ S) (hm0 : 0 < m) (hmE : m ≤ n / k) (hdm : ¬ d ∣ m) :
      X ≤ m ∧ m ≡ X [MOD d] :=
    ⟨B.min'_le m (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hm0, hmE⟩, hm⟩, hdm⟩),
      ((htwo m hm hmE).resolve_left hdm).trans hXu.symm⟩
  have hcop : Nat.Coprime X d := by
    have hdiv : Nat.gcd X d ∣ A.gcd id := by
      apply Finset.dvd_gcd
      intro m hm
      obtain ⟨hmI, hmS⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm0, hmE⟩ := Finset.mem_Icc.mp hmI
      by_cases hdm : d ∣ m
      · exact (Nat.gcd_dvd_right X d).trans hdm
      have h := (hclass m hmS hm0 hmE hdm).2.of_dvd (Nat.gcd_dvd_right X d)
      exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr
        (Nat.gcd_dvd_left X d)))
    rw [show A.gcd id = 1 from hgcd] at hdiv
    exact Nat.eq_one_of_dvd_one hdiv
  have hhalf : n / k < 2 * X := by
    rw [two_mul]
    by_contra! hle
    rcases htwo _ (S.add_mem hXS hXS) hle with h | h
    · rw [← mul_two] at h
      exact (Nat.not_le_of_lt (show 2 < d by omega))
        (Nat.le_of_dvd (by decide) (hcop.symm.dvd_of_dvd_mul_left h))
    · have hsum : X + X ≡ X + 0 [MOD d] := by
        rw [add_zero]
        exact h.trans hXu.symm
      exact hdX (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel (Nat.ModEq.refl X) hsum))
  refine ⟨hkd, ?_, ?_⟩
  · have hA0 : (A.filter (d ∣ ·)).card ≤ (n / k - 0) / d := by
      apply card_le_div hd
      intro m hm
      obtain ⟨hmA, hdm⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm0, hmE⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hmA).1
      exact ⟨hm0, hmE, Nat.modEq_zero_iff_dvd.mpr hdm⟩
    have hA1 : B.card ≤ (n / k - X) / d + 1 := by
      apply card_le_div_add_one
      intro m hm
      obtain ⟨hmA, hdm⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmI, hmS⟩ := Finset.mem_filter.mp hmA
      obtain ⟨hm0, hmE⟩ := Finset.mem_Icc.mp hmI
      obtain ⟨hlo, hmod⟩ := hclass m hmS hm0 hmE hdm
      exact ⟨hlo, hmE, hmod⟩
    change d * A.card ≤ _
    rw [← Finset.card_filter_add_card_filter_not (s := A) (d ∣ ·)]
    refine (Nat.mul_le_mul_left d (Nat.add_le_add hA0 hA1)).trans ?_
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have := Nat.mul_div_le (n / k - 0) d
    have := Nat.mul_div_le (n / k - X) d
    omega
  · obtain ⟨H, hH⟩ := exists_mul_modEq_of_gcd_dvd (x := X) (n := n) hd
      (by rw [hcop.gcd_eq_one]; exact one_dvd n)
    have hmod := ((Nat.mod_modEq H d).mul_right X).trans hH
    refine ⟨X, H % d, hXS, hX0, hXE, hhalf, hcop, hclass, ?_, Nat.mod_lt _ hd, hmod⟩
    by_contra! hz
    rw [show H % d = 0 by omega, Nat.zero_mul] at hmod
    exact hdn (Nat.modEq_zero_iff_dvd.mp hmod.symm)

end Erdos361.Reciprocal
