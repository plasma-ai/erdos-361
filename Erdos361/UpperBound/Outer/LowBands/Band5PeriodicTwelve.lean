module

public import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Erdos361.UpperBound.Outer.LowBands.Sparse
import Erdos361.UpperBound.Outer.LowBands.Strips
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.NormNum

/-! # Sparse dividing shifted quotients at order twelve

At most three labels fit by the sparse fiber count. A four-label support omitting the
shifted zero target has two absent doubles, and the half strips give the same bound.
-/

@[expose] public section

open Filter

namespace Erdos361

open Certificates.LowBandsDense

private def band5_twelve_triples (i j k : ZMod 12) : List (ZMod 12) :=
  [0, i, j, k].flatMap fun x => [0, i, j, k].flatMap fun y => [0, i, j, k].map fun z => x + y + z

private abbrev band5_twelve_check (i j k : ZMod 12) : Prop :=
  (i + i ∉ [0, i, j, k] ∧ j + j ∉ [0, i, j, k]) ∨
  (i + i ∉ [0, i, j, k] ∧ k + k ∉ [0, i, j, k]) ∨
  (j + j ∉ [0, i, j, k] ∧ k + k ∉ [0, i, j, k]) ∨
  (-(i + i) ∈ band5_twelve_triples i j k ∧ -(j + j) ∈ band5_twelve_triples i j k ∧
    -(k + k) ∈ band5_twelve_triples i j k)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem band5_twelve_absent_doubles :
    ∀ i j k : ZMod 12, i ≠ 0 → j ≠ 0 → k ≠ 0 → i ≠ j → i ≠ k → j ≠ k →
      band5_twelve_check i j k := by
  let check (i j k : Fin 12) : Bool :=
    let x : ZMod 12 := i.val
    let y : ZMod 12 := j.val
    let z : ZMod 12 := k.val
    decide (x = 0 ∨ y = 0 ∨ z = 0 ∨ x = y ∨ x = z ∨ y = z) ||
      decide (band5_twelve_check x y z)
  have checked : (List.finRange 12).all (fun i => (List.finRange 12).all (fun j =>
      (List.finRange 12).all (fun k => check i j k))) = true := by
    dsimp only [check]
    decide +kernel
  intro i j k hi hj hk hij hik hjk
  let I : Fin 12 := ⟨i.val, i.val_lt⟩
  let J : Fin 12 := ⟨j.val, j.val_lt⟩
  let K : Fin 12 := ⟨k.val, k.val_lt⟩
  have hI := List.all_eq_true.mp checked I (List.mem_finRange I)
  have hJ := List.all_eq_true.mp hI J (List.mem_finRange J)
  have hK := List.all_eq_true.mp hJ K (List.mem_finRange K)
  simp only [check, I, J, K, ZMod.natCast_zmod_val, Bool.or_eq_true, decide_eq_true_eq,
    hi, hj, hk, hij, hik, hjk, or_false, false_or] at hK
  exact hK

private theorem band5_twelve_double_set {A : Finset (ZMod 12)} (h0 : 0 ∈ A) (hA : A.card = 4)
    {r : ZMod 12} (hr : r ∈ A) (hW : ¬ WordSum A 3 (-(r + r))) :
    ∃ Z : Finset (ZMod 12), Z.card = 2 ∧ ∀ z ∈ Z, z ∈ A ∧ z + z ∉ A := by
  have hAE : (A.erase 0).card = 3 := by have := Finset.card_erase_add_one h0; omega
  obtain ⟨i, j, k, hij, hik, hjk, htriple⟩ := Finset.card_eq_three.mp hAE
  have hi0 := Finset.ne_of_mem_erase (show i ∈ A.erase 0 by simp [htriple])
  have hj0 := Finset.ne_of_mem_erase (show j ∈ A.erase 0 by simp [htriple])
  have hk0 := Finset.ne_of_mem_erase (show k ∈ A.erase 0 by simp [htriple])
  have hAeq : A = {0, i, j, k} := by rw [← Finset.insert_erase h0, htriple]
  have hmiss : -(r + r) ∉ band5_twelve_triples i j k := by
    intro h
    simp only [band5_twelve_triples, List.mem_flatMap, List.mem_map] at h
    obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ := h
    have hmem (r : ZMod 12) (hr : r ∈ [0, i, j, k]) : r ∈ A := by simpa [hAeq] using hr
    exact hW ⟨[x, y, z], by simp, by simp [hmem x hx, hmem y hy, hmem z hz], by
      simpa [add_assoc] using hxyz⟩
  have finish (c q : ZMod 12) (hcq : c ≠ q) (hc : c ∈ A) (hq : q ∈ A)
      (hcabs : c + c ∉ A) (hqabs : q + q ∉ A) :
      ∃ Z : Finset (ZMod 12), Z.card = 2 ∧ ∀ z ∈ Z, z ∈ A ∧ z + z ∉ A := by
    refine ⟨{c, q}, Finset.card_pair hcq, ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact ⟨hc, hcabs⟩
    · obtain rfl := Finset.mem_singleton.mp h
      exact ⟨hq, hqabs⟩
  rcases band5_twelve_absent_doubles i j k hi0 hj0 hk0 hij hik hjk
    with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | hhit
  · exact finish i j hij (by simp [hAeq]) (by simp [hAeq])
      (by simpa [hAeq] using h₁) (by simpa [hAeq] using h₂)
  · exact finish i k hik (by simp [hAeq]) (by simp [hAeq])
      (by simpa [hAeq] using h₁) (by simpa [hAeq] using h₂)
  · exact finish j k hjk (by simp [hAeq]) (by simp [hAeq])
      (by simpa [hAeq] using h₁) (by simpa [hAeq] using h₂)

  · have hrl : r = 0 ∨ r = i ∨ r = j ∨ r = k := by simpa [hAeq] using hr
    rcases hrl with rfl | rfl | rfl | rfl
    · exact False.elim (hW ⟨[], by simp, by simp, by simp⟩)
    · exact False.elim (hmiss hhit.1)
    · exact False.elim (hmiss hhit.2.1)
    · exact False.elim (hmiss hhit.2.2)

/-- **Sparse dividing order twelve.** The half-strip count gives the join bound
at this proper quotient. -/
theorem band5_periodic_twelve_sparse_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hn : ∀ᶠ n : ℕ in U, 12 ∣ n) {r : ZMod 12}
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 12 ∣ leastPositive (S n) ∧
      r ∈ rowResidues (S n) 12 ⌊(4 / 21 : ℝ) * n⌋₊ ∧
      Support 12 3 (rowResidues (S n) 12 ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) 12 ⌊(4 / 21 : ℝ) * n⌋₊) 3 ((n : ZMod 12) - (r + r)))
    (hhalf : ∀ᶠ n : ℕ in U, ∀ c : ZMod 12,
      2 * (windowFiber (S n) (leastPositive (S n)) 12 ⌊(4 / 21 : ℝ) * n⌋₊ c).card ≤
        leastPositive (S n) / 12) :
    P (4 / 21) ≤ 1 / 42 := by
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 12 ⌊(4 / 21 : ℝ) * n⌋₊
  obtain ⟨n, hn12, ⟨-, -, hr, hS, hW⟩, hAn⟩ := (hn.and (hrow.and hA)).exists
  rw [hAn] at hr hS hW
  rw [(ZMod.natCast_eq_zero_iff n 12).mpr hn12, zero_sub] at hW
  by_cases hsmall : A.card ≤ 3
  · refine (profile_le_of_sparse (m := 3) hP.toIsProfile ht (by norm_num : 0 < 12) ?_).trans
      (by norm_num)
    exact (hrow.and (hA.and hhalf)).mono fun _ h =>
      ⟨h.1.1, h.1.2.1, h.2.1.symm ▸ hsmall, h.2.2⟩
  have hcard : A.card = 4 := by have := hS.card; omega
  obtain ⟨Z, hZcard, hZ⟩ := band5_twelve_double_set hS.zero_mem hcard hr hW
  refine (profile_le_of_halfStrips hP.toIsProfile ht hZ (by omega) ?_).trans ?_
  · exact (hrow.and (hA.and hhalf)).mono fun _ h => ⟨h.1.1, h.1.2.1, h.2.1, h.2.2⟩
  · norm_num [hcard, hZcard]

end Erdos361
