module

public import Erdos361.Exact.CriticalMultiples
import Erdos361.UpperBound.Outer.Counting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-!
# Lower edges of the ramps at the last two switches

A common nonzero residue with enough short representatives must
have label one. Those representatives and distinct prefix multiples
then exclude any term far below its label threshold.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The missing multiples cost less than the reserved deficit at either order. -/
theorem final_ramp_forbid {r v N : ℕ} {A : Finset ℕ} (hr : r = 10 ∨ r = 12)
    (hN : 3 * v ≤ N) (ha : Avoids A (r * v))
    (hh : 1000000000000 * ((multiplesInInterval N (r + 1) \ A).card + 1) ≤ v) :
    ∀ B ⊆ A, (∀ x ∈ B, ¬ (r + 1) ∣ x) → (∑ x ∈ B, x) ≡ r * v [MOD r + 1] →
      (∑ x ∈ B, x) + v / 100000000 ≤ r * v → False := by
  intro B hB hd hmod hsum
  have hsub : B ⊆ A \ multiplesInInterval N (r + 1) := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨hB hx, ?_⟩
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact hd x hx ⟨i, hi.symm⟩
  apply forbid_deficit_of_multiples (k := 8) (Nat.succ_pos r) ha hsub hmod.dvd'
  · have hcost : 13 * (8 * (2 * ((multiplesInInterval N (r + 1) \ A).card + 2 * 8) + 3)) ≤
        v / 100000000 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 100000000)).mpr
      linarith only [hh, Nat.zero_le (multiplesInInterval N (r + 1) \ A).card]
    exact (Nat.mul_le_mul_right _ (show r + 1 ≤ 13 by omega)).trans (hcost.trans (by omega))
  · have h := Nat.lt_mul_div_succ N (Nat.succ_pos r)
    rw [Nat.mul_succ] at h
    rw [Nat.mul_left_comm]
    have := Nat.mul_le_mul_right v (show r ≤ 12 by omega)
    omega
  · omega

private theorem final_ramp_sum {x p : ℕ} {C : Finset ℕ}
    (hC : ∀ y ∈ C, y ≡ x [MOD p]) : (∑ y ∈ C, y) ≡ C.card * x [MOD p] := by
  induction C using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert y C hy ih =>
    rw [Finset.sum_insert hy, Finset.card_insert_of_notMem hy, Nat.succ_mul, Nat.add_comm _ x]
    exact (hC y (Finset.mem_insert_self _ _)).add
      (ih fun z hz => hC z (Finset.mem_insert_of_mem hz))

/-- The tested term may lie outside the prefix or among the short representatives. -/
theorem final_ramp_edge_of_near {r v N x : ℕ} {A B : Finset ℕ} (hr : r = 10 ∨ r = 12)
    (hp : ¬ (r + 1) ∣ r * v) (hN : 3 * v ≤ N) (ha : Avoids A (r * v))
    (hh : 1000000000000 * ((multiplesInInterval N (r + 1) \ A).card + 1) ≤ v)
    (hx : ¬ (r + 1) ∣ x) (hc : r ≤ B.card) (hB : B ⊆ A)
    (hy : ∀ y ∈ B, y ≡ x [MOD r + 1] ∧ y ≤ v + v / 100000) :
    ∀ y ∈ A, ∀ j : ℕ, j ≤ r → y ≡ j * v [MOD r + 1] → j * v ≤ y + v / 1000 := by
  have hforbid := final_ramp_forbid hr hN ha hh
  have hprime : Nat.Prime (r + 1) := by rcases hr with rfl | rfl <;> decide
  have hnon (z : ℕ) (hz : z ∈ B) : ¬ (r + 1) ∣ z :=
    fun h => hx (((hy z hz).1.dvd_iff (dvd_refl _)).mp h)
  have hsum (C : Finset ℕ) (hC : C ⊆ B) : (∑ y ∈ C, y) ≤ C.card * (v + v / 100000) := by
    simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul C (fun y => y) (v + v / 100000)
      (fun y hyC => (hy y (hC hyC)).2)
  have hxv : x ≡ v [MOD r + 1] := by
    have hcop := ((Nat.Prime.coprime_iff_not_dvd hprime).mpr hx).symm
    have hd : Nat.gcd x (r + 1) ∣ r * v := by rw [hcop.gcd_eq_one]; exact one_dvd _
    obtain ⟨j, hj⟩ := exists_mul_modEq_of_gcd_dvd (Nat.succ_pos r) hd
    let i := j % (r + 1)
    have hi : i ≤ r := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
    have him : i * x ≡ r * v [MOD r + 1] := ((Nat.mod_modEq j _).mul_right x).trans hj
    rcases hi.eq_or_lt with he | hlt
    · rw [he] at him
      exact Nat.ModEq.cancel_left_of_coprime (by rcases hr with rfl | rfl <;> decide) him
    obtain ⟨C, hC, hcard⟩ := Finset.exists_subset_card_eq (hi.trans hc)
    apply False.elim
    apply hforbid C (hC.trans hB) (fun z hz => hnon z (hC hz))
    · have h := final_ramp_sum (C := C) (fun z hz => (hy z (hC hz)).1)
      rw [hcard] at h
      exact h.trans him
    · have hle := (hsum C hC).trans
        (Nat.mul_le_mul_right _ (show C.card ≤ r - 1 by omega))
      rcases hr with rfl | rfl <;> omega
  intro y hyA j hj hm
  by_contra! hlow
  have hjpos : 0 < j := by
    by_contra! h
    rw [show j = 0 by omega, Nat.zero_mul] at hlow
    omega
  have hny : ¬ (r + 1) ∣ y := by
    intro hd
    have h := hprime.dvd_mul.mp ((hm.dvd_iff (dvd_refl _)).mp hd)
    exact (Nat.not_dvd_of_pos_of_lt hjpos (by omega)) (h.resolve_right
      (fun h => hp (dvd_mul_of_dvd_right h r)))
  have hsize := Finset.pred_card_le_card_erase (s := B) (a := y)
  obtain ⟨C, hC, hcard⟩ := Finset.exists_subset_card_eq (show r - j ≤ (B.erase y).card by omega)
  have hCB := hC.trans (Finset.erase_subset _ _)
  have hnot : y ∉ C := fun h => (Finset.mem_erase.mp (hC h)).1 rfl
  have heq : j * v + C.card * v = r * v := by
    rw [← Nat.add_mul, show j + C.card = r by omega]
  apply hforbid (insert y C) (Finset.insert_subset hyA (hCB.trans hB))
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact hny
    · exact hnon z (hCB h)
  · rw [Finset.sum_insert hnot, ← heq]
    exact hm.add (final_ramp_sum fun z hz => (hy z (hCB hz)).1.trans hxv)
  · rw [Finset.sum_insert hnot]
    have hle := hsum C hCB
    rw [Nat.mul_add] at hle
    have := Nat.mul_le_mul_right (v / 100000) (show C.card ≤ 11 by omega)
    omega

end Erdos361.Reciprocal
