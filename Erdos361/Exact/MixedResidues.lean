module

public import Erdos361.Exact.CriticalMultiples
import Erdos361.UpperBound.Outer.Counting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exceptional residue in the mixed progression

With modulus k + 2 coprime to n, every nonmultiple has residue (j + 1)n
for some j ≤ k. Adjoining j terms near n/(k + 1) of residue −n hits
the target residue. The dense multiples would complete this sum unless
j = k and the original nonmultiple is itself large.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem mixed_index {x n k : ℕ} (hcop : Nat.Coprime n (k + 2))
    (hdiv : ¬ (k + 2) ∣ x) :
    ∃ j ≤ k, x ≡ (j + 1) * n [MOD k + 2] := by
  obtain ⟨a, ha⟩ := exists_mul_modEq_of_gcd_dvd (show 0 < k + 2 by omega)
    (show Nat.gcd n (k + 2) ∣ x by rw [hcop.gcd_eq_one]; exact one_dvd _)
  have h := ha.symm.trans ((Nat.mod_modEq a (k + 2)).mul_right n).symm
  have hlt := Nat.mod_lt a (show 0 < k + 2 by omega)
  have hnz : a % (k + 2) ≠ 0 := by
    intro heq
    rw [heq, Nat.zero_mul] at h
    exact hdiv (Nat.modEq_zero_iff_dvd.mp h)
  refine ⟨a % (k + 2) - 1, by omega, ?_⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ a % (k + 2))]

private theorem mixed_sum_dvd {B : Finset ℕ} {d n : ℕ} (hB : ∀ b ∈ B, d ∣ b + n) :
    d ∣ (∑ b ∈ B, b) + B.card * n := by
  have h : d ∣ ∑ b ∈ B, (b + n) := Finset.dvd_sum hB
  simpa [Finset.sum_add_distrib] using h

private theorem mixed_sum_bound {B : Finset ℕ} {k N n : ℕ}
    (hc : B.card ≤ k)
    (hB : ∀ b ∈ B, 8 * (k + 1) * (k + 1) * b ≤ 8 * (k + 1) * n + N) :
    4 * (k + 1) * (∑ b ∈ B, b) ≤ 4 * B.card * n + N := by
  have h := Finset.sum_le_sum hB
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * (k + 1) by omega)
  linarith only [h, Nat.mul_le_mul_right N (show B.card ≤ 2 * (k + 1) by omega)]

private theorem mixed_hit {A : Finset ℕ} {k N n x j : ℕ} (hj : j ≤ k)
    (hcop : Nat.Coprime n (k + 2)) (hx : x ∈ A) (hdiv : ¬ (k + 2) ∣ x)
    (hmod : x ≡ (j + 1) * n [MOD k + 2])
    (hnear : k + 1 ≤ (A.filter (fun z => (k + 2) ∣ z + n ∧
      8 * (k + 1) * (k + 1) * z ≤ 8 * (k + 1) * n + N)).card) :
    ∃ B ⊆ A \ multiplesInInterval N (k + 2),
      (∑ b ∈ B, b) ≡ n [MOD k + 2] ∧
      4 * (k + 1) * (∑ b ∈ B, b) ≤ 4 * (k + 1) * x + 4 * j * n + N := by
  let C := A.filter (fun z => (k + 2) ∣ z + n ∧
    8 * (k + 1) * (k + 1) * z ≤ 8 * (k + 1) * n + N)
  change k + 1 ≤ C.card at hnear
  have hsize := Finset.pred_card_le_card_erase (s := C) (a := x)
  obtain ⟨D, hD, hcard⟩ := Finset.exists_subset_card_eq
    (show j ≤ (C.erase x).card by omega)
  have hDC := hD.trans (Finset.erase_subset _ _)
  have hdx : x ∉ D := fun h => (Finset.mem_erase.mp (hD h)).1 rfl
  have hDv (b : ℕ) (hb : b ∈ D) : (k + 2) ∣ b + n :=
    (Finset.mem_filter.mp (hDC hb)).2.1
  refine ⟨insert x D, ?_, ?_, ?_⟩
  · apply Finset.insert_subset_iff.mpr
    constructor
    · refine Finset.mem_sdiff.mpr ⟨hx, fun h => ?_⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact hdiv (dvd_mul_right _ _)
    · intro b hb
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (hDC hb)).1, fun h => ?_⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      have hd := (Nat.dvd_add_right (dvd_mul_right (k + 2) i)).mp (hDv _ hb)
      have := Nat.dvd_gcd hd (dvd_refl _)
      rw [hcop.gcd_eq_one, Nat.dvd_one] at this
      omega
  · have hs := mixed_sum_dvd hDv
    rw [hcard, Nat.add_comm (∑ b ∈ D, b)] at hs
    rw [Finset.sum_insert hdx]
    have h := hmod.add_right (∑ b ∈ D, b)
    rw [Nat.succ_mul, Nat.add_comm (j * n), Nat.add_assoc] at h
    exact h.trans (Nat.add_modEq_left_iff.mpr hs)
  · have h := mixed_sum_bound (hcard.le.trans hj)
      (fun _ hb => (Finset.mem_filter.mp (hDC hb)).2.2)
    rw [hcard] at h
    rw [Finset.sum_insert hdx, Nat.mul_add]
    omega

private theorem mixed_gap {A B : Finset ℕ} {k N n : ℕ}
    (hn : n = k * N) (hav : Avoids A n) (hN : (k + 1) * (k + 2) ≤ N)
    (hholes : 4 * (k + 1) * (k + 2) *
      (2 * k * (2 * ((multiplesInInterval N (k + 2) \ A).card + 4 * k) + 3)) ≤ N)
    (hB : B ⊆ A \ multiplesInInterval N (k + 2)) (hmod : (∑ b ∈ B, b) ≡ n [MOD k + 2]) :
    4 * (k + 1) * n < 4 * (k + 1) * (∑ b ∈ B, b) + N := by
  by_contra! h
  have hd : 0 < k + 2 := by omega
  have hr : 0 < 4 * (k + 1) := by omega
  have hle : ∑ b ∈ B, b ≤ n := Nat.le_of_mul_le_mul_left
    ((Nat.le_add_right _ _).trans h) hr
  apply forbid_deficit_of_multiples (k := 2 * k) hd hav hB hmod.dvd' _ _ hle
  · apply Nat.le_of_mul_le_mul_left _ hr
    rw [Nat.mul_sub, ← Nat.mul_assoc, show 2 * (2 * k) = 4 * k by omega]
    exact hholes.trans (Nat.le_sub_of_add_le (by omega))
  · have hV := (Nat.le_div_iff_mul_le hd).mpr hN
    have hreach : N ≤ (k + 2) * (2 * (N / (k + 2))) := by
      refine (Nat.lt_mul_div_succ N hd).le.trans (Nat.mul_le_mul_left _ ?_)
      omega
    calc
      n ≤ k * ((k + 2) * (2 * (N / (k + 2)))) := hn.le.trans (Nat.mul_le_mul_left k hreach)
      _ = (k + 2) * (2 * k * (N / (k + 2))) := by ring

/-- All nonmultiples lie in the residue class −n, and every k + 1 of
them have total at least n − N. The nearby progression needs only k + 1
points below the prescribed upper endpoint. -/
theorem mixed_residues {A : Finset ℕ} {k N n : ℕ}
    (hk : 3 ≤ k) (hn : n = k * N) (hcop : Nat.Coprime n (k + 2))
    (hA : A ⊆ Finset.Icc 1 N) (hav : Avoids A n)
    (hN : (k + 1) * (k + 2) ≤ N)
    (hholes : 4 * (k + 1) * (k + 2) *
      (2 * k * (2 * ((multiplesInInterval N (k + 2) \ A).card + 4 * k) + 3)) ≤ N)
    (hnear : k + 1 ≤ (A.filter (fun z => (k + 2) ∣ z + n ∧
      8 * (k + 1) * (k + 1) * z ≤ 8 * (k + 1) * n + N)).card) :
    (∀ x ∈ A, ¬ (k + 2) ∣ x → (k + 2) ∣ x + n) ∧
    (∀ B ⊆ A.filter (fun x => ¬ (k + 2) ∣ x), B.card = k + 1 → n ≤ (∑ b ∈ B, b) + N) := by
  have hlarge (x : ℕ) (hx : x ∈ A) (hdiv : ¬ (k + 2) ∣ x) :
      (k + 2) ∣ x + n ∧ n ≤ (k + 1) * x + N := by
    obtain ⟨j, hj, hmod⟩ := mixed_index hcop hdiv
    obtain ⟨B, hB, hbmod, hb⟩ := mixed_hit hj hcop hx hdiv hmod hnear
    have hgap := mixed_gap hn hav hN hholes hB hbmod
    have hjk : j = k := by
      by_contra hne
      have hjn := Nat.mul_le_mul_right n (show j + 1 ≤ k by omega)
      have hxN := Nat.mul_le_mul_left (k + 1) (Finset.mem_Icc.mp (hA hx)).2
      have hkN := Nat.mul_le_mul_right N hk
      linarith only [hgap, hb, hjn, hxN, hkN, hn]
    subst j
    constructor
    · apply Nat.modEq_zero_iff_dvd.mp
      have hxmod := hmod.add_right n
      rw [← Nat.succ_mul] at hxmod
      exact hxmod.trans (dvd_mul_right _ _).modEq_zero_nat
    · linarith only [hgap, hb, Nat.zero_le N]
  refine ⟨fun x hx hdiv => (hlarge x hx hdiv).1, ?_⟩
  intro B hB hcard
  have hsum : (∑ _b ∈ B, n) ≤ ∑ b ∈ B, ((k + 1) * b + N) := by
    apply Finset.sum_le_sum
    intro b hb
    obtain ⟨ha, hd⟩ := Finset.mem_filter.mp (hB hb)
    exact (hlarge b ha hd).2
  rw [Finset.sum_const, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
    smul_eq_mul, smul_eq_mul, hcard, ← Nat.mul_add] at hsum
  exact Nat.le_of_mul_le_mul_left hsum (Nat.succ_pos k)

/-- Every k + 1 exceptions with total at most n force a missing
multiple of k + 2 in the ambient interval. -/
theorem mixed_deficits {A : Finset ℕ} {k N n : ℕ}
    (hk : 3 ≤ k) (hn : n = k * N) (hcop : Nat.Coprime n (k + 2))
    (hA : A ⊆ Finset.Icc 1 N) (hav : Avoids A n)
    (hN : (k + 1) * (k + 2) ≤ N)
    (hholes : 4 * (k + 1) * (k + 2) *
      (2 * k * (2 * ((multiplesInInterval N (k + 2) \ A).card + 4 * k) + 3)) ≤ N)
    (hnear : k + 1 ≤ (A.filter (fun z => (k + 2) ∣ z + n ∧
      8 * (k + 1) * (k + 1) * z ≤ 8 * (k + 1) * n + N)).card) :
    (∀ x ∈ A.filter (fun x => ¬ (k + 2) ∣ x), (k + 2) ∣ x + n) ∧
    (∀ B ⊆ A.filter (fun x => ¬ (k + 2) ∣ x), B.card = k + 1 → (∑ b ∈ B, b) ≤ n →
      n - (∑ b ∈ B, b) ∈ multiplesInInterval N (k + 2) \ A) := by
  obtain ⟨hmod, hdef⟩ := mixed_residues hk hn hcop hA hav hN hholes hnear
  have hdiv (x : ℕ) (hx : x ∈ A.filter (fun z => ¬ (k + 2) ∣ z)) : (k + 2) ∣ x + n :=
    hmod x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  refine ⟨hdiv, ?_⟩
  intro B hB hcard hle
  have hBA := hB.trans (Finset.filter_subset _ A)
  have hlt := lt_of_le_of_ne hle (hav B (Finset.mem_powerset.mpr hBA))
  have hd : (k + 2) ∣ n - (∑ b ∈ B, b) := by
    have hs := mixed_sum_dvd (fun b hb => hdiv b (hB hb))
    rw [hcard] at hs
    have ht : (k + 2) ∣ n + (k + 1) * n := by
      rw [Nat.add_comm n, ← Nat.succ_mul]
      exact dvd_mul_right _ _
    exact (Nat.ModEq.add_right_cancel' _ (hs.modEq_zero_nat.trans ht.zero_modEq_nat)).dvd'
  let z := n - (∑ b ∈ B, b)
  have hz : 0 < z := Nat.sub_pos_of_lt hlt
  have hzN : z ≤ N := Nat.sub_le_iff_le_add'.mpr (hdef B hB hcard)
  refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨z / (k + 2), Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hz hd) (by omega), Nat.div_le_div_right hzN⟩,
      Nat.mul_div_cancel' hd⟩
  · intro hzA
    have hzB : z ∉ B := fun h => (Finset.mem_filter.mp (hB h)).2 hd
    apply hav (insert z B) (Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hzA, hBA⟩))
    rw [Finset.sum_insert hzB, Nat.sub_add_cancel hle]

end Erdos361.Reciprocal
