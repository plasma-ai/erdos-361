module

public import Erdos361.Reciprocal.Definitions
public import Mathlib.Data.Nat.ModEq
import Erdos361.UpperBound.Outer.Counting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic

/-!
# Lower bounds on the classes modulo eleven

Ten small terms in a single nonzero residue force that residue to be
v. Otherwise at most nine of them leave a large deficit divisible by
eleven. Adding some of the ten terms to any other chosen term then
bounds that term from below in terms of its label.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem eleven_residue {v : ℕ} (hv : ¬ 11 ∣ v) (x : ℕ) :
    ∃ j : ℕ, j ≤ 10 ∧ x ≡ j * v [MOD 11] := by
  have hcop := ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11)).mpr hv).symm
  have hd : Nat.gcd v 11 ∣ x := by rw [hcop.gcd_eq_one]; exact one_dvd _
  obtain ⟨j, hj⟩ := exists_mul_modEq_of_gcd_dvd (by decide : 0 < 11) hd
  exact ⟨j % 11, Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)),
    hj.symm.trans ((Nat.mod_modEq j 11).mul_right v).symm⟩

/-- Every term has a label between zero and ten. -/
theorem eleven_label {v : ℕ} (h11 : ¬ 11 ∣ 10 * v) (x : ℕ) :
    ∃ j : ℕ, j ≤ 10 ∧ x ≡ j * v [MOD 11] :=
  eleven_residue (fun h => h11 (dvd_mul_of_dvd_right h 10)) x

/-- The labels are unique since v is coprime to eleven. -/
theorem eleven_unique {v i j : ℕ} (h11 : ¬ 11 ∣ 10 * v)
    (hi : i ≤ 10) (hj : j ≤ 10) (heq : i * v ≡ j * v [MOD 11]) : i = j := by
  have hv : ¬ 11 ∣ v := fun h => h11 (dvd_mul_of_dvd_right h 10)
  have hcop := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11)).mpr hv
  exact (Nat.ModEq.cancel_right_of_coprime hcop.gcd_eq_one heq).eq_of_lt_of_lt (by omega) (by omega)

private theorem eleven_sum {x : ℕ} {C : Finset ℕ}
    (hC : ∀ y ∈ C, y ≡ x [MOD 11]) : (∑ y ∈ C, y) ≡ C.card * x [MOD 11] := by
  induction C using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert y C hy ih =>
    rw [Finset.sum_insert hy, Finset.card_insert_of_notMem hy, Nat.succ_mul, Nat.add_comm _ x]
    exact (hC y (Finset.mem_insert_self _ _)).add
      (ih fun z hz => hC z (Finset.mem_insert_of_mem hz))

/-- A supply of ten short terms forces each label to start near its
threshold, even when the term being tested belongs to that supply. -/
theorem eleven_edge {v x : ℕ} {A B : Finset ℕ} (hv : 1000000000000 ≤ v)
    (h11 : ¬ 11 ∣ 10 * v) (hx : ¬ 11 ∣ x) (hc : 10 ≤ B.card) (hB : B ⊆ A)
    (hy : ∀ y ∈ B, y ≡ x [MOD 11] ∧ y ≤ v + v / 100000)
    (hforbid : ∀ C ⊆ A, (∀ y ∈ C, ¬ 11 ∣ y) → (∑ y ∈ C, y) ≡ 10 * v [MOD 11] →
      (∑ y ∈ C, y) + v / 100000000 ≤ 10 * v → False) :
    ∀ y ∈ A, ∀ j : ℕ, j ≤ 10 → y ≡ j * v [MOD 11] → j * v ≤ y + v / 1000 := by
  have hnon (z : ℕ) (hz : z ∈ B) : ¬ 11 ∣ z :=
    fun h => hx (((hy z hz).1.dvd_iff (dvd_refl 11)).mp h)
  have hsum (C : Finset ℕ) (hC : C ⊆ B) : (∑ y ∈ C, y) ≤ C.card * (v + v / 100000) := by
    simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul C (fun y => y) (v + v / 100000)
      (fun y hyC => (hy y (hC hyC)).2)
  have hxv : x ≡ v [MOD 11] := by
    obtain ⟨i, hi, him⟩ := eleven_residue hx (10 * v)
    rcases hi.eq_or_lt with rfl | hlt
    · exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 11 10 = 1) him.symm
    obtain ⟨C, hC, hcard⟩ := Finset.exists_subset_card_eq (hi.trans hc)
    apply False.elim
    apply hforbid C (hC.trans hB) (fun z hz => hnon z (hC hz))
    · have h := eleven_sum (C := C) (fun z hz => (hy z (hC hz)).1)
      rw [hcard] at h
      exact h.trans him.symm
    · have hle := (hsum C hC).trans
        (Nat.mul_le_mul_right _ (show C.card ≤ 9 by omega))
      omega
  intro y hyA j hj hm
  by_contra! hlow
  have hjpos : 0 < j := by
    by_contra! h
    rw [show j = 0 by omega, Nat.zero_mul] at hlow
    omega
  have hny : ¬ 11 ∣ y := by
    intro hd
    have hm0 : j * v ≡ 0 * v [MOD 11] := by
      rw [Nat.zero_mul]
      exact hm.symm.trans hd.modEq_zero_nat
    have := eleven_unique h11 hj (by decide : 0 ≤ 10) hm0
    omega
  have hsize := Finset.pred_card_le_card_erase (s := B) (a := y)
  obtain ⟨C, hC, hcard⟩ := Finset.exists_subset_card_eq (show 10 - j ≤ (B.erase y).card by omega)
  have hCB := hC.trans (Finset.erase_subset _ _)
  have hnot : y ∉ C := fun h => (Finset.mem_erase.mp (hC h)).1 rfl
  have heq : j * v + C.card * v = 10 * v := by
    rw [← Nat.add_mul, show j + C.card = 10 by omega]
  apply hforbid (insert y C) (Finset.insert_subset hyA (hCB.trans hB))
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact hny
    · exact hnon z (hCB h)
  · rw [Finset.sum_insert hnot, ← heq]
    exact hm.add (eleven_sum fun z hz => (hy z (hCB hz)).1.trans hxv)
  · rw [Finset.sum_insert hnot]
    have hle := hsum C hCB
    rw [Nat.mul_add] at hle
    have := Nat.mul_le_mul_right (v / 100000) (show C.card ≤ 9 by omega)
    omega

end Erdos361.Reciprocal
