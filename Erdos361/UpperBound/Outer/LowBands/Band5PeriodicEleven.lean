module

public import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Erdos361.UpperBound.Outer.LowBands.Band5PeriodicStripBounds
import Erdos361.UpperBound.Outer.LowBands.PrimeBranch
import Erdos361.UpperBound.Outer.LowBands.Sparse
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Sparse order-eleven shifted quotients

At rank three an absent double gives the usual half-strip improvement. At rank four,
two doubles are absent, and one of those labels pairs with the remaining nonzero
label through an absent sum. Their strip widths add to at most the cutoff.
-/

@[expose] public section

open Filter

namespace Erdos361

open Certificates.LowBandsDense

private def band5_eleven_triples (i j k : ZMod 11) : List (ZMod 11) :=
  [0, i, j, k].flatMap fun x => [0, i, j, k].flatMap fun y => [0, i, j, k].map fun z => x + y + z

private def band5_eleven_paired (c q v : ZMod 11) : Prop :=
  c + c ∉ [0, c, q, v] ∧ q + q ∉ [0, c, q, v] ∧ c + v ∉ [0, c, q, v]

private instance (c q v : ZMod 11) : Decidable (band5_eleven_paired c q v) := by
  unfold band5_eleven_paired
  infer_instance

private theorem band5_eleven_paired_shapes :
    ∀ i j k : ZMod 11, i ≠ 0 → j ≠ 0 → k ≠ 0 → i ≠ j → i ≠ k → j ≠ k →
      (band5_eleven_triples i j k).dedup.length < 11 →
      band5_eleven_paired i j k ∨ band5_eleven_paired i k j ∨ band5_eleven_paired j i k ∨
        band5_eleven_paired j k i ∨ band5_eleven_paired k i j ∨ band5_eleven_paired k j i := by
  decide +kernel

private theorem band5_eleven_absent_double_pair :
    ∀ i j : ZMod 11, i ≠ 0 → j ≠ 0 → i ≠ j →
      i + i ∉ [0, i, j] ∨ j + j ∉ [0, i, j] := by
  decide +kernel

private theorem band5_eleven_paired_of_support {A : Finset (ZMod 11)}
    (h0 : 0 ∈ A) (hcard : A.card = 4) {b : ZMod 11} (hW : ¬ WordSum A 3 b) :
    ∃ c q v : ZMod 11, c ≠ 0 ∧ q ≠ 0 ∧ v ≠ 0 ∧ c ≠ q ∧ c ≠ v ∧ q ≠ v ∧
      A = {0, c, q, v} ∧ c + c ∉ A ∧ q + q ∉ A ∧ c + v ∉ A := by
  have hAE : (A.erase 0).card = 3 := by have := Finset.card_erase_add_one h0; omega
  obtain ⟨i, j, k, hij, hik, hjk, htriple⟩ := Finset.card_eq_three.mp hAE
  have hi0 := Finset.ne_of_mem_erase (show i ∈ A.erase 0 by simp [htriple])
  have hj0 := Finset.ne_of_mem_erase (show j ∈ A.erase 0 by simp [htriple])
  have hk0 := Finset.ne_of_mem_erase (show k ∈ A.erase 0 by simp [htriple])
  have hAeq : A = {0, i, j, k} := by rw [← Finset.insert_erase h0, htriple]
  have hb : b ∉ band5_eleven_triples i j k := by
    intro h
    simp only [band5_eleven_triples, List.mem_flatMap, List.mem_map] at h
    obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ := h
    have hmem (r : ZMod 11) (hr : r ∈ [0, i, j, k]) : r ∈ A := by simpa [hAeq] using hr
    exact hW ⟨[x, y, z], by simp, by simp [hmem x hx, hmem y hy, hmem z hz], by
      simpa [add_assoc] using hxyz⟩
  have hlen : (band5_eleven_triples i j k).dedup.length < 11 := by
    rw [← List.card_toFinset]
    have hb' : b ∉ (band5_eleven_triples i j k).toFinset := by simpa only [List.mem_toFinset] using hb
    simpa only [ZMod.card] using Finset.card_lt_univ_of_notMem hb'
  have finish (c q v : ZMod 11) (hc0 : c ≠ 0) (hq0 : q ≠ 0) (hv0 : v ≠ 0)
      (hcq : c ≠ q) (hcv : c ≠ v) (hqv : q ≠ v) (heq : A = {0, c, q, v})
      (hp : band5_eleven_paired c q v) :
      ∃ c q v : ZMod 11, c ≠ 0 ∧ q ≠ 0 ∧ v ≠ 0 ∧ c ≠ q ∧ c ≠ v ∧ q ≠ v ∧
        A = {0, c, q, v} ∧ c + c ∉ A ∧ q + q ∉ A ∧ c + v ∉ A := by
    exact ⟨c, q, v, hc0, hq0, hv0, hcq, hcv, hqv, heq, by simpa [band5_eleven_paired, heq] using hp⟩
  rcases band5_eleven_paired_shapes i j k hi0 hj0 hk0 hij hik hjk hlen with h | h | h | h | h | h
  · exact finish i j k hi0 hj0 hk0 hij hik hjk hAeq h
  · exact finish i k j hi0 hk0 hj0 hik hij hjk.symm (by rw [hAeq, Finset.pair_comm j k]) h
  · exact finish j i k hj0 hi0 hk0 hij.symm hjk hik (by rw [hAeq, Finset.insert_comm i j]) h
  · exact finish j k i hj0 hk0 hi0 hjk hij.symm hik.symm (by
      rw [hAeq, Finset.insert_comm i j, Finset.pair_comm i k]) h
  · exact finish k i j hk0 hi0 hj0 hik.symm hjk.symm hij (by
      rw [hAeq, Finset.pair_comm j k, Finset.insert_comm i k]) h
  · exact finish k j i hk0 hj0 hi0 hjk.symm hik.symm hij.symm (by
      rw [hAeq, Finset.pair_comm j k, Finset.insert_comm i k, Finset.pair_comm i j]) h

/-- **Sparse order eleven.** An aperiodic shifted support with sparse fibers satisfies the
band-five join bound. -/
theorem band5_periodic_eleven_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) {r : ZMod 11}
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 11 ∣ leastPositive (S n) ∧
      Support 11 3 (rowResidues (S n) 11 ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) 11 ⌊(4 / 21 : ℝ) * n⌋₊) 3 ((n : ZMod 11) - (r + r)))
    (hhalf : ∀ᶠ n : ℕ in U, ∀ c : ZMod 11,
      2 * (windowFiber (S n) (leastPositive (S n)) 11 ⌊(4 / 21 : ℝ) * n⌋₊ c).card ≤
        leastPositive (S n) / 11) :
    P (4 / 21) ≤ 1 / 42 := by
  classical
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 11 ⌊(4 / 21 : ℝ) * n⌋₊
  obtain ⟨n, ⟨-, -, hS, hW⟩, hAn⟩ := (hrow.and hA).exists
  rw [hAn] at hS hW
  by_cases hsmall : A.card ≤ 2
  · refine (profile_le_of_sparse (m := 2) hP.toIsProfile ht (by norm_num : 0 < 11) ?_).trans
      (by norm_num)
    exact (hrow.and (hA.and hhalf)).mono fun _ h =>
      ⟨h.1.1, h.1.2.1, h.2.1.symm ▸ hsmall, h.2.2⟩
  by_cases hthree : A.card = 3
  · have hAE : (A.erase 0).card = 2 := by have := Finset.card_erase_add_one hS.zero_mem; omega
    obtain ⟨i, j, hij, hpair⟩ := Finset.card_eq_two.mp hAE
    have hi0 := Finset.ne_of_mem_erase (show i ∈ A.erase 0 by simp [hpair])
    have hj0 := Finset.ne_of_mem_erase (show j ∈ A.erase 0 by simp [hpair])
    have heq : A = {0, i, j} := by rw [← Finset.insert_erase hS.zero_mem, hpair]
    obtain ⟨c, hc, habs⟩ : ∃ c ∈ A, c + c ∉ A := by
      rcases band5_eleven_absent_double_pair i j hi0 hj0 hij with h | h
      · exact ⟨i, by simp [heq], by simpa [heq] using h⟩
      · exact ⟨j, by simp [heq], by simpa [heq] using h⟩
    have hZ : ∀ z ∈ ({c} : Finset (ZMod 11)), z ∈ A ∧ z + z ∉ A := by
      intro z hz
      rw [Finset.mem_singleton.mp hz]
      exact ⟨hc, habs⟩
    refine (profile_le_of_halfStrips hP.toIsProfile ht hZ (by simp [hthree]) ?_).trans ?_
    · exact (hrow.and (hA.and hhalf)).mono fun _ h => ⟨h.1.1, h.1.2.1, h.2.1, h.2.2⟩
    · norm_num [hthree]
  have hcard : A.card = 4 := by have := hS.card; omega
  obtain ⟨c, q, v, hc0, hq0, hv0, hcq, hcv, hqv, hAeq, -, hqq, hcv'⟩ :=
    band5_eleven_paired_of_support hS.zero_mem hcard hW
  refine profile_le_of_eventually_card_le hP.toIsProfile (C := 4) ?_
  filter_upwards [hrow, hA, hhalf] with n hrow hAn hfib
  obtain ⟨hx, hdx, -, -⟩ := hrow
  set x := leastPositive (S n)
  set E := ⌊(4 / 21 : ℝ) * n⌋₊
  let F (c : ZMod 11) := labelMembers (S n) E 11 c
  have hxS : x ∈ S n := leastPositive_mem hx
  have hpos (c : ZMod 11) (y : ℕ) (hy : y ∈ F c) : x ≤ y :=
    Nat.sInf_le ⟨(mem_labelMembers.mp hy).1, (mem_labelMembers.mp hy).2.2.1⟩
  have hnat : 8 * (11 * semigroupPrefixCard (S n) E) ≤ 11 * E + 352 := by
    rcases lt_or_ge E x with hxE | hxE
    · have hzero : semigroupPrefixCard (S n) E = 0 := by
        rw [← sum_labelMembers_card (e := 11)]
        exact Finset.sum_eq_zero fun c _ => Finset.card_eq_zero.mpr
          (Finset.eq_empty_of_forall_notMem fun y hy =>
            (not_le_of_gt hxE) ((hpos c y hy).trans (mem_labelMembers.mp hy).2.1))
      rw [hzero]
      omega
    -- Each member of one paired label and each member of the other sum above the cutoff.
    have hpair (y z : ℕ) (hy : y ∈ F c) (hz : z ∈ F v) : E < y + z := by
      obtain ⟨-, -, hyS, hyc⟩ := mem_labelMembers.mp hy
      obtain ⟨-, -, hzS, hzv⟩ := mem_labelMembers.mp hz
      by_contra! hle
      have hmem := natCast_mem_rowResidues (x := 11) ((S n).add_mem hyS hzS) hle
      rw [hAn, Nat.cast_add, hyc, hzv] at hmem
      exact hcv' hmem
    obtain ⟨L, M, hxL, hxM, hLM, hLmin, hMmin⟩ :
        ∃ L M : ℕ, x ≤ L ∧ x ≤ M ∧ E ≤ L + M ∧
          (∀ y ∈ F c, L ≤ y) ∧ (∀ y ∈ F v, M ≤ y) := by
      rcases (F c).eq_empty_or_nonempty with he | hne
      · exact ⟨E, x, hxE, le_rfl, by omega, by simp [he], hpos v⟩
      rcases (F v).eq_empty_or_nonempty with he | hnv
      · exact ⟨x, E, le_rfl, hxE, by omega, hpos c, by simp [he]⟩
      obtain ⟨L, hL, hLmin⟩ := (F c).exists_min_image id hne
      obtain ⟨M, hM, hMmin⟩ := (F v).exists_min_image id hnv
      exact ⟨L, M, hpos c L hL, hpos v M hM, (hpair L M hL hM).le, hLmin, hMmin⟩
    have hwidth : E - L + (E - M) ≤ E := by omega
    have hstrip := halfStripLength_band5_eleven_le hx hxE (by omega : E - L ≤ E - x)
      (by omega : E - M ≤ E - x) hwidth
    have hminq (y : ℕ) (hy : y ∈ F q) : E - E / 2 ≤ y := by
      obtain ⟨-, -, hyS, hyq⟩ := mem_labelMembers.mp hy
      by_contra! hh
      have hmem := natCast_mem_rowResidues (x := 11) ((S n).add_mem hyS hyS) (show y + y ≤ E by omega)
      rw [hAn, Nat.cast_add, hyq] at hmem
      exact hqq hmem
    have hzero := card_labelMembers_le_exact_halfStrip hxS hx (by norm_num) hdx (hpos 0) (hfib 0)
    have hq := card_labelMembers_le_exact_halfStrip hxS hx (by norm_num) hdx hminq (hfib q)
    rw [show E - (E - E / 2) = E / 2 by omega] at hq
    have hc := card_labelMembers_le_exact_halfStrip hxS hx (by norm_num) hdx hLmin (hfib c)
    have hv := card_labelMembers_le_exact_halfStrip hxS hx (by norm_num) hdx hMmin (hfib v)
    change 2 * (11 * (F 0).card) ≤ halfStripLength x (E - x) + 2 * 11 at hzero
    change 2 * (11 * (F q).card) ≤ halfStripLength x (E / 2) + 2 * 11 at hq
    change 2 * (11 * (F c).card) ≤ halfStripLength x (E - L) + 2 * 11 at hc
    change 2 * (11 * (F v).card) ≤ halfStripLength x (E - M) + 2 * 11 at hv
    have hcount : semigroupPrefixCard (S n) E = (F 0).card + (F c).card + (F q).card + (F v).card := by
      rw [← sum_labelMembers_card (e := 11)]
      have hout (c : ZMod 11) (hc : c ∉ A) : (F c).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun y hy => by
          obtain ⟨-, hyE, hyS, hyc⟩ := mem_labelMembers.mp hy
          exact hc (hAn ▸ hyc ▸ natCast_mem_rowResidues hyS hyE))
      change ∑ c, (F c).card = _
      rw [← Finset.sum_subset (Finset.subset_univ A) (fun c _ hc => hout c hc), hAeq,
        Finset.sum_insert (by simp [hc0.symm, hq0.symm, hv0.symm]),
        Finset.sum_insert (by simp [hcq, hcv]), Finset.sum_pair hqv]
      omega
    rw [hcount]
    simp only [Nat.mul_add]
    omega
  have hreal : (8 : ℝ) * (11 * semigroupPrefixCard (S n) E) ≤ 11 * E + 352 := by exact_mod_cast hnat
  have hE : (E : ℝ) ≤ (4 / 21 : ℝ) * n := Nat.floor_le (by positivity)
  linarith

end Erdos361
