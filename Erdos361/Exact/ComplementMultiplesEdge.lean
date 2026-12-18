module

public import Erdos361.Exact.CriticalMultiples
import Erdos361.UpperBound.Outer.Counting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exceptions to the multiples model at the complementary endpoint

Few empty pairs force many chosen terms just above the prefix in the
residue of any exception. A short sum of these terms cannot hit the
target residue. Thus only the last possible multiplier remains.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem complement_sum_modEq {x q : ℕ} {B : Finset ℕ}
    (hB : ∀ y ∈ B, y ≡ x [MOD q]) : (∑ y ∈ B, y) ≡ B.card * x [MOD q] := by
  induction B using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert y B hy ih =>
    rw [Finset.sum_insert hy, Finset.card_insert_of_notMem hy, Nat.succ_mul, Nat.add_comm _ x]
    exact (hB y (Finset.mem_insert_self _ _)).add
      (ih fun z hz => hB z (Finset.mem_insert_of_mem hz))

private theorem complement_residue {k D n x : ℕ} (hk : 3 ≤ k)
    (hn : n = k * D) (he : 2 ∣ n) (hq : k < leastNondivisor n)
    (hx : ¬ (k + 1) ∣ x)
    (hmiss : ∀ j : ℕ, j < k → ¬ j * x ≡ n [MOD k + 1]) :
    x ≡ D [MOD k + 1] ∧ 2 ∣ k := by
  have hg : Nat.gcd x (k + 1) < k + 1 := by
    refine lt_of_le_of_ne (Nat.gcd_le_right x (Nat.succ_pos k)) ?_
    intro heq
    exact hx (heq ▸ Nat.gcd_dvd_left x (k + 1))
  have hgd := dvd_of_lt_leastNondivisor (Nat.gcd_pos_of_pos_right x (Nat.succ_pos k))
    (by omega : Nat.gcd x (k + 1) < leastNondivisor n)
  obtain ⟨j, hj⟩ := exists_mul_modEq_of_gcd_dvd (Nat.succ_pos k) hgd
  have hm := ((Nat.mod_modEq j (k + 1)).mul_right x).trans hj
  have heq : j % (k + 1) = k :=
    le_antisymm (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos k)))
      (le_of_not_gt fun h => hmiss _ h hm)
  rw [heq, hn] at hm
  have hres : x ≡ D [MOD k + 1] := by
    apply hm.add_left_cancel
    rw [← Nat.succ_mul, ← Nat.succ_mul]
    exact (dvd_mul_right (k + 1) x).modEq_zero_nat.trans
      (dvd_mul_right (k + 1) D).zero_modEq_nat
  refine ⟨hres, ?_⟩
  by_contra ho
  have hD : 2 ∣ D := by
    rw [hn, Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, show k % 2 = 1 by omega] at he
    simpa [Nat.dvd_iff_mod_eq_zero] using he
  obtain ⟨d, hd⟩ := hD
  apply hmiss (k / 2) (by omega)
  apply (hres.mul_left _).trans
  rw [hn, hd, ← Nat.mul_assoc, ← Nat.mul_assoc]
  have heq : k * 2 = k / 2 * 2 + (k + 1) := by omega
  rw [heq, Nat.add_mul]
  exact Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)

private theorem complement_candidates {k D n x m : ℕ} {A : Finset ℕ}
    (hk : 3 ≤ k) (hn : n = k * D) (hx : x ∈ A) (hxD : x < D)
    (hdiv : ¬ (k + 1) ∣ x) (hblock : 2 * (k + 1) + (k + 1) * (2 * k) ≤ m)
    (hroom : 2 * k * ((2 * k + 1) * m) ≤ D)
    (hholes : ((Finset.Ioc (D - 1) (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)).card ≤ k)
    (hforbid : ∀ B ⊆ A \ multiplesInInterval D (k + 1),
      (∑ b ∈ B, b) ≡ n [MOD k + 1] → (∑ b ∈ B, b) + m ≤ n → False) :
    ∃ T : Finset ℕ, k ≤ T.card ∧ ∀ y ∈ T,
      y ∈ A ∧ D < y ∧ y ≤ D + 2 * m ∧ y ≡ x [MOD k + 1] := by
  let q := k + 1
  have hq : 0 < q := Nat.succ_pos k
  let r := q - (D + m) % q
  let a := D + m + r + x % q
  let C := (Finset.range (2 * k)).image (fun i => a + q * i)
  have hc : C.card = 2 * k := by
    unfold C
    rw [Finset.card_image_of_injective _ (show Function.Injective
      (fun i : ℕ => a + q * i) from fun _ _ h =>
        Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel h)), Finset.card_range]
  have hC (y : ℕ) (hy : y ∈ C) :
      D + m ≤ y ∧ y ≤ D + 2 * m ∧ y ≡ x [MOD k + 1] := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    have hqi := Nat.mul_le_mul_left q (Finset.mem_range.mp hi).le
    have hr : r ≤ q := Nat.sub_le _ _
    have hres := Nat.mod_lt x hq
    change 2 * q + q * (2 * k) ≤ m at hblock
    refine ⟨by unfold a; omega, by unfold a; omega, ?_⟩
    have hd : q ∣ D + m + r := by
      refine ⟨(D + m) / q + 1, ?_⟩
      rw [Nat.mul_succ]
      have := Nat.mod_add_div (D + m) q
      have := Nat.mod_lt (D + m) hq
      unfold r
      omega
    change a + q * i ≡ x [MOD q]
    unfold a Nat.ModEq
    rw [Nat.add_mul_mod_self_left, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add]
    simp
  have hsmall : 4 * m < D := by
    have h := Nat.mul_le_mul (show 5 ≤ 2 * k by omega)
      (Nat.le_mul_of_pos_left m (show 0 < 2 * k + 1 by omega))
    omega
  have hn3 : 3 * D ≤ n := (Nat.mul_le_mul_right D hk).trans_eq hn.symm
  have hsub : C \ A ⊆ (Finset.Ioc (D - 1) (n / 2)).filter
      (fun y => y ∉ A ∧ n - y ∉ A) := by
    intro y hy
    obtain ⟨hyC, hyA⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨hlo, hhi, hmod⟩ := hC y hyC
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hyA, ?_⟩
    intro hny
    have hx' : x ∉ multiplesInInterval D q := by
      intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact hdiv ⟨i, hi.symm⟩
    have hy' : n - y ∉ multiplesInInterval D q := fun h =>
      (show D < n - y by omega).not_ge (Finset.mem_Icc.mp
        (multiplesInInterval_subset _ hq h)).2
    apply hforbid {x, n - y} (Finset.insert_subset (Finset.mem_sdiff.mpr ⟨hx, hx'⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hny, hy'⟩)))
    · rw [Finset.sum_pair (by omega : x ≠ n - y)]
      exact (hmod.symm.add_right _).trans (by rw [Nat.add_sub_of_le (by omega : y ≤ n)])
    · rw [Finset.sum_pair (by omega : x ≠ n - y)]
      omega
  refine ⟨C ∩ A, ?_, ?_⟩
  · have := (Finset.card_le_card hsub).trans hholes
    have := Finset.card_sdiff_add_card_inter C A
    omega
  · intro y hy
    obtain ⟨hyC, hyA⟩ := Finset.mem_inter.mp hy
    obtain ⟨hlo, hrest⟩ := hC y hyC
    exact ⟨hyA, by omega, hrest⟩

/-- Every exception must lie near the upper endpoint, be congruent to
it modulo k+1, and have k even. -/
theorem complement_multiples_edge {k D n x m : ℕ} {A : Finset ℕ}
    (hk : 3 ≤ k) (hn : n = k * D) (hq : k < leastNondivisor n)
    (hx : x ∈ A) (hxD : x < D) (hdiv : ¬ (k + 1) ∣ x)
    (hblock : 2 * (k + 1) + (k + 1) * (2 * k) ≤ m)
    (hroom : 2 * k * ((2 * k + 1) * m) ≤ D)
    (hholes : ((Finset.Ioc (D - 1) (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)).card ≤ k)
    (hforbid : ∀ B ⊆ A \ multiplesInInterval D (k + 1),
      (∑ b ∈ B, b) ≡ n [MOD k + 1] → (∑ b ∈ B, b) + m ≤ n → False) :
    x ≡ D [MOD k + 1] ∧ 2 ∣ k ∧ 2 * k * (D - x) ≤ D := by
  obtain ⟨T, hT, hmem⟩ := complement_candidates hk hn hx hxD hdiv hblock hroom hholes hforbid
  have he : 2 ∣ n := dvd_of_lt_leastNondivisor (by decide) (by omega)
  have hchoice (j : ℕ) (hj : j ≤ k) : ∃ B ⊆ A \ multiplesInInterval D (k + 1),
      x ∉ B ∧ (∑ b ∈ B, b) ≡ j * x [MOD k + 1] ∧ (∑ b ∈ B, b) ≤ j * (D + 2 * m) := by
    obtain ⟨B, hB, hcard⟩ := Finset.exists_subset_card_eq (hj.trans hT)
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨hyA, hyD, _⟩ := hmem y (hB hy)
      exact Finset.mem_sdiff.mpr ⟨hyA, fun h => hyD.not_ge (Finset.mem_Icc.mp
        (multiplesInInterval_subset D (Nat.succ_pos k) h)).2⟩
    · exact fun h => hxD.asymm (hmem x (hB h)).2.1
    · rw [← hcard]
      exact complement_sum_modEq fun y hy => (hmem y (hB hy)).2.2.2
    · simpa only [smul_eq_mul, hcard] using Finset.sum_le_card_nsmul B (fun y => y) (D + 2 * m)
        (fun y hy => (hmem y (hB hy)).2.2.1)
  have hlim : (2 * k + 1) * m ≤ D :=
    (Nat.le_mul_of_pos_left _ (show 0 < 2 * k by omega)).trans hroom
  have hstep (j : ℕ) (hj : j < k) :
      j * (D + 2 * m) + m + D ≤ n + (2 * k + 1) * m := by
    have h₁ := Nat.mul_le_mul_right D (show j + 1 ≤ k from hj)
    have h₂ := Nat.mul_le_mul_right m hj.le
    rw [Nat.succ_mul, ← hn] at h₁
    linarith only [h₁, h₂]
  obtain ⟨hres, hpar⟩ := complement_residue hk hn he hq hdiv (by
    intro j hj hmod
    obtain ⟨B, hB, _, hBmod, hBsum⟩ := hchoice j hj.le
    exact hforbid B hB (hBmod.trans hmod) (by have := hstep j hj; omega))
  refine ⟨hres, hpar, le_trans (Nat.mul_le_mul_left _ ?_) hroom⟩
  by_contra! hbig
  let j := k - 1
  have hj : j < k := by unfold j; omega
  obtain ⟨B, hB, hnot, hmod, hsum⟩ := hchoice j hj.le
  have hx' : x ∈ A \ multiplesInInterval D (k + 1) := by
    refine Finset.mem_sdiff.mpr ⟨hx, ?_⟩
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact hdiv ⟨i, hi.symm⟩
  apply hforbid (insert x B) (Finset.insert_subset hx' hB)
  · rw [Finset.sum_insert hnot, Nat.add_comm x]
    have h := hmod.add (Nat.ModEq.refl x)
    rw [← Nat.succ_mul, show j.succ = k by unfold j; omega] at h
    rw [hn]
    exact h.trans (hres.mul_left k)
  · rw [Finset.sum_insert hnot]
    have := hstep j hj
    omega

end Erdos361.Reciprocal
