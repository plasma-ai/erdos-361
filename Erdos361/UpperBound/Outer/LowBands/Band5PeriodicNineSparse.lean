module

public import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Erdos361.UpperBound.Outer.LowBands.Band5PeriodicStripBounds
import Erdos361.UpperBound.Outer.LowBands.PrimeBranch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Sparse order-nine shifted quotients

At order nine, the two nonzero labels of a three-label shifted support have absent words
of length two and at most three, respectively. The subgroup of order three is the only
exception to that residue calculation, and it hits the shifted target. The three exact
half strips therefore fit within the band-five join bound.
-/

@[expose] public section

open Filter

namespace Erdos361

open Certificates.LowBandsDense

private theorem band5_nine_sparse_shapes :
    ∀ i j : ZMod 9, i ≠ 0 → j ≠ 0 → i ≠ j →
      (i + i ∉ [0, i, j] ∧ (j + j ∉ [0, i, j] ∨ j + (j + j) ∉ [0, i, j])) ∨
      (j + j ∉ [0, i, j] ∧ (i + i ∉ [0, i, j] ∨ i + (i + i) ∉ [0, i, j])) ∨
      (i = 3 ∧ j = 6) ∨ (i = 6 ∧ j = 3) := by
  decide +kernel

/-- **Sparse shifted quotient 9 with three labels.** At targets divisible by three, exact
half strips of the zero class and the two nonzero classes give the join bound. -/
theorem band5_periodic_nine_sparse_three_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hn : ∀ᶠ n : ℕ in U, 3 ∣ n) {r : ZMod 9}
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 9 ∣ leastPositive (S n) ∧
      r ∈ rowResidues (S n) 9 ⌊(4 / 21 : ℝ) * n⌋₊ ∧
      (rowResidues (S n) 9 ⌊(4 / 21 : ℝ) * n⌋₊).card = 3 ∧
      ¬ WordSum (rowResidues (S n) 9 ⌊(4 / 21 : ℝ) * n⌋₊) 3 ((n : ZMod 9) - (r + r)))
    (hhalf : ∀ᶠ n : ℕ in U, ∀ c : ZMod 9,
      2 * (windowFiber (S n) (leastPositive (S n)) 9 ⌊(4 / 21 : ℝ) * n⌋₊ c).card ≤
        leastPositive (S n) / 9) :
    P (4 / 21) ≤ 1 / 42 := by
  refine profile_le_of_eventually_card_le hP.toIsProfile (C := 3) ?_
  filter_upwards [hn, hrow, hhalf] with n hn hrow hfib
  obtain ⟨hx, hdx, hr, hcard, hW⟩ := hrow
  set x := leastPositive (S n)
  set E := ⌊(4 / 21 : ℝ) * n⌋₊
  set A := rowResidues (S n) 9 E
  have hz : 0 ∈ A := zero_mem_rowResidues _ _ _
  have hAE : (A.erase 0).card = 2 := by
    rw [Finset.card_erase_of_mem hz]
    exact congrArg (· - 1) hcard
  obtain ⟨i, j, hij, hpair⟩ := Finset.card_eq_two.mp hAE
  have hi0 := Finset.ne_of_mem_erase (show i ∈ A.erase 0 by simp [hpair])
  have hj0 := Finset.ne_of_mem_erase (show j ∈ A.erase 0 by simp [hpair])
  have hAeq : A = {0, i, j} := by rw [← Finset.insert_erase hz, hpair]
  have hb : (n : ZMod 9) = 0 ∨ (n : ZMod 9) = 3 ∨ (n : ZMod 9) = 6 := by
    rw [← ZMod.natCast_mod]
    have : n % 9 = 0 ∨ n % 9 = 3 ∨ n % 9 = 6 := by omega
    rcases this with h | h | h <;> rw [h] <;> simp
  have hAne : A ≠ {0, 3, 6} := by
    intro h
    have hhit : (n : ZMod 9) - (r + r) ∈ ([0, 3, 6] : List (ZMod 9)) :=
      (by decide : ∀ b r : ZMod 9, b = 0 ∨ b = 3 ∨ b = 6 → r ∈ [0, 3, 6] →
        b - (r + r) ∈ [0, 3, 6]) _ _ hb (by simpa [h] using hr)
    exact hW ⟨[(n : ZMod 9) - (r + r)], by simp, by simpa [h] using hhit, by simp⟩
  obtain ⟨c, q, hc0, hq0, hcq, hA', habs, hqabs⟩ :
      ∃ c q : ZMod 9, c ≠ 0 ∧ q ≠ 0 ∧ c ≠ q ∧ A = {0, c, q} ∧ c + c ∉ A ∧
        (q + q ∉ A ∨ q + (q + q) ∉ A) := by
    rcases band5_nine_sparse_shapes i j hi0 hj0 hij with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨i, j, hi0, hj0, hij, hAeq, by simpa [hAeq] using h1, by simpa [hAeq] using h2⟩
    · exact ⟨j, i, hj0, hi0, hij.symm, by rw [hAeq, Finset.pair_comm i j],
        by simpa [hAeq] using h1, by simpa [hAeq] using h2⟩
    · exact False.elim (hAne hAeq)
    · exact False.elim (hAne (by rwa [Finset.pair_comm (3 : ZMod 9) 6]))
  have hxS : x ∈ S n := leastPositive_mem hx
  have hpos (c : ZMod 9) (y : ℕ) (hy : y ∈ labelMembers (S n) E 9 c) : x ≤ y :=
    Nat.sInf_le ⟨(mem_labelMembers.mp hy).1, (mem_labelMembers.mp hy).2.2.1⟩
  have hnat : 8 * (9 * semigroupPrefixCard (S n) E) ≤ 9 * E + 216 := by
    rcases lt_or_ge E x with hxE | hxE
    · have hzero : semigroupPrefixCard (S n) E = 0 := by
        rw [← sum_labelMembers_card (e := 9)]
        exact Finset.sum_eq_zero fun c _ => Finset.card_eq_zero.mpr
          (Finset.eq_empty_of_forall_notMem fun y hy =>
            (not_le_of_gt hxE) ((hpos c y hy).trans (mem_labelMembers.mp hy).2.1))
      rw [hzero]
      omega
    have hzero := card_labelMembers_le_exact_halfStrip hxS hx (by norm_num) hdx (hpos 0) (hfib 0)
    have hminc (y : ℕ) (hy : y ∈ labelMembers (S n) E 9 c) : E - E / 2 ≤ y := by
      obtain ⟨-, -, hyS, hyc⟩ := mem_labelMembers.mp hy
      by_contra! hh
      have hcc := natCast_mem_rowResidues (x := 9) ((S n).add_mem hyS hyS) (show y + y ≤ E by omega)
      rw [Nat.cast_add, hyc] at hcc
      exact habs hcc
    have hminq (y : ℕ) (hy : y ∈ labelMembers (S n) E 9 q) : E - 2 * E / 3 ≤ y := by
      obtain ⟨-, -, hyS, hyq⟩ := mem_labelMembers.mp hy
      by_contra! hh
      rcases hqabs with hdbl | htrp
      · have hqq := natCast_mem_rowResidues (x := 9) ((S n).add_mem hyS hyS) (show y + y ≤ E by omega)
        rw [Nat.cast_add, hyq] at hqq
        exact hdbl hqq
      · have hqq := natCast_mem_rowResidues (x := 9) ((S n).add_mem hyS ((S n).add_mem hyS hyS))
          (show y + (y + y) ≤ E by omega)
        rw [Nat.cast_add, Nat.cast_add, hyq] at hqq
        exact htrp hqq
    have hnonzero := card_labelMembers_le_exact_halfStrip hxS hx (by norm_num) hdx hminc (hfib c)
    have hthird := card_labelMembers_le_exact_halfStrip hxS hx (by norm_num) hdx hminq (hfib q)
    rw [show E - (E - E / 2) = E / 2 by omega] at hnonzero
    rw [show E - (E - 2 * E / 3) = 2 * E / 3 by omega] at hthird
    have hcount : semigroupPrefixCard (S n) E = (labelMembers (S n) E 9 0).card +
        (labelMembers (S n) E 9 c).card + (labelMembers (S n) E 9 q).card := by
      rw [← sum_labelMembers_card (e := 9)]
      have hout (c : ZMod 9) (hc : c ∉ A) : (labelMembers (S n) E 9 c).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun y hy => by
          obtain ⟨-, hyE, hyS, hyc⟩ := mem_labelMembers.mp hy
          exact hc (hyc ▸ natCast_mem_rowResidues hyS hyE))
      rw [← Finset.sum_subset (Finset.subset_univ A) (fun c _ hc => hout c hc), hA',
        Finset.sum_insert (by simp [hc0.symm, hq0.symm]), Finset.sum_pair hcq, add_assoc]
    have hstrip := halfStripLength_band5_nine_le hx hxE
    rw [hcount]
    simp only [Nat.mul_add]
    omega
  have hreal : (8 : ℝ) * (9 * semigroupPrefixCard (S n) E) ≤ 9 * E + 216 := by exact_mod_cast hnat
  have hE : (E : ℝ) ≤ (4 / 21 : ℝ) * n := Nat.floor_le (by positivity)
  linarith

end Erdos361
