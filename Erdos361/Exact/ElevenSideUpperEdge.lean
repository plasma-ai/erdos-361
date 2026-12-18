module

public import Erdos361.Exact.CriticalMultiples
import all Erdos361.Exact.ElevenRampEdge
import Erdos361.Exact.ElevenSideUpperOrder
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Label thresholds from the missing multiples of eleven -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A competitive prefix forces label one to have ten small terms.
Adding at most nine of them to any other term gives the threshold
for its class. The error depends only on the missing multiples. -/
theorem eleven_ramp_edge {v N D : ℕ} {A P : Finset ℕ} (h11 : ¬ 11 ∣ 10 * v)
    (hN₀ : 220 * v ≤ 100 * N) (hN₁ : 100 * N ≤ 390 * v)
    (hD : 10000 * ((multiplesInInterval N 11 \ A).card + 1) ≤ D) (hDv : 10000 * D ≤ v)
    (ha : Avoids A (10 * v)) (hPA : P ⊆ A) (hP : P ⊆ Finset.Icc 1 N)
    (hsize₂ : 3 * N ≤ 11 * P.card + 3 * v + 200)
    (hsize₃ : 4 * N ≤ 11 * P.card + 6 * v + 200) :
    ∀ y ∈ A, ∀ j : ℕ, j ≤ 10 → y ≡ j * v [MOD 11] → j * v ≤ y + 100 * D := by
  have hforbid : ∀ C ⊆ A, (∀ x ∈ C, ¬ 11 ∣ x) → (∑ x ∈ C, x) ≡ 10 * v [MOD 11] →
      (∑ x ∈ C, x) + D ≤ 10 * v → False := by
    intro C hC hd hmod hsum
    have hsub : C ⊆ A \ multiplesInInterval N 11 := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨hC hx, ?_⟩
      intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact hd x hx ⟨i, hi.symm⟩
    have hcost : 11 * (8 * (2 * ((multiplesInInterval N 11 \ A).card + 2 * 8) + 3)) ≤ D := by
      linarith only [hD, Nat.zero_le (multiplesInInterval N 11 \ A).card]
    exact forbid_deficit_of_multiples (k := 8) (by decide) ha hsub hmod.dvd'
      (hcost.trans (by omega)) (by omega) (by omega)
  obtain ⟨x, B, hx, hc, hBP, hy⟩ := eleven_ramp_order (by omega) hDv hN₀ hN₁ hP
    hsize₂ hsize₃ (fun C hC => hforbid C (hC.trans hPA))
  have hB := hBP.trans hPA
  have hnon (z : ℕ) (hz : z ∈ B) : ¬ 11 ∣ z :=
    fun h => hx (((hy z hz).1.dvd_iff (dvd_refl 11)).mp h)
  have hsum (C : Finset ℕ) (hC : C ⊆ B) : (∑ y ∈ C, y) ≤ C.card * (v + 10 * D) := by
    simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul C (fun y => y) (v + 10 * D)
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
    have := Nat.mul_le_mul_right (10 * D) (show C.card ≤ 9 by omega)
    omega

/-- The label thresholds near the three-tenths transition. -/
theorem eleven_side_edge {v N D : ℕ} {A P : Finset ℕ} (h11 : ¬ 11 ∣ 10 * v)
    (hN₀ : 295 * v ≤ 100 * N) (hN₁ : 100 * N ≤ 308 * v)
    (hD : 10000 * ((multiplesInInterval N 11 \ A).card + 1) ≤ D) (hDv : 10000 * D ≤ v)
    (ha : Avoids A (10 * v)) (hPA : P ⊆ A) (hP : P ⊆ Finset.Icc 1 N)
    (hsize₂ : 3 * N ≤ 11 * P.card + 3 * v + 200)
    (hsize₃ : 4 * N ≤ 11 * P.card + 6 * v + 200) :
    ∀ y ∈ A, ∀ j : ℕ, j ≤ 10 → y ≡ j * v [MOD 11] → j * v ≤ y + 100 * D :=
  eleven_ramp_edge h11 (by omega) (by omega) hD hDv ha hPA hP hsize₂ hsize₃

end Erdos361.Reciprocal
