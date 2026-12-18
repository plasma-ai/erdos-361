module

public import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Erdos361.UpperBound.Outer.LowBands.Sparse
import Erdos361.UpperBound.Outer.LowBands.Strips
import Erdos361.UpperBound.Outer.LowBands.PrimeBranch
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Sparse shifted quotients at order thirteen

The threefold support has at most four labels. Two absent doubles suffice for the standard
half-strip bound. If there is only one absent double, the other two nonzero labels have
absent triples. Their strips are shorter, and combining the strip bounds with the common
lower endpoint removes the scale.
-/

@[expose] public section

open Filter

namespace Erdos361

open Certificates.LowBandsDense

private theorem band5_thirteen_has_absent_double {A : Finset (ZMod 13)} (h0 : 0 ∈ A)
    (hA : A.card = 4) :
    ∃ c ∈ A, c + c ∉ A := by
  by_contra! h
  have hne : ∃ c ∈ A, c ≠ 0 := by
    by_contra! hn
    have hsub : A ⊆ ({0} : Finset (ZMod 13)) := fun c hc => by simp [hn c hc]
    have := Finset.card_le_card hsub
    simp [hA] at this
  obtain ⟨c, hc, hc0⟩ := hne
  have hsub : ({0, c, (2 : ℕ) • c, (4 : ℕ) • c, (8 : ℕ) • c} : Finset (ZMod 13)) ⊆ A := by
    have h2 : (2 : ℕ) • c ∈ A := by simpa only [two_nsmul] using h c hc
    have h4 : (4 : ℕ) • c ∈ A := by
      rw [show (4 : ℕ) • c = 2 • c + 2 • c by abel]
      exact h _ h2
    have h8 : (8 : ℕ) • c ∈ A := by
      rw [show (8 : ℕ) • c = 4 • c + 4 • c by abel]
      exact h _ h4
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨h0, hc, h2, h4, h8⟩
  have hcard := (by decide : ∀ c : ZMod 13, c ≠ 0 →
    ({0, c, (2 : ℕ) • c, (4 : ℕ) • c, (8 : ℕ) • c} : Finset (ZMod 13)).card = 5) c hc0
  have := Finset.card_le_card hsub
  omega

private theorem band5_thirteen_absent_triple {A : Finset (ZMod 13)} (h0 : 0 ∈ A)
    (hA : A.card = 4) {k : ZMod 13}
    (hdouble : ∀ c ∈ A, c + c ∉ A → c = k)
    {c : ZMod 13} (hc : c ∈ A) (hc0 : c ≠ 0) (hck : c ≠ k) :
    c + (c + c) ∉ A := by
  have hc2 : c + c ∈ A := by
    by_contra hh
    exact hck (hdouble c hc hh)
  intro hc3
  let B : Finset (ZMod 13) := {0, c, c + c, c + (c + c)}
  have hB : B ⊆ A := by
    simp only [B, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨h0, hc, hc2, hc3⟩
  obtain ⟨hBcard, hfour, hsix, hne⟩ := (by decide : ∀ c : ZMod 13, c ≠ 0 →
      let B : Finset (ZMod 13) := {0, c, c + c, c + (c + c)}
      B.card = 4 ∧ (c + c) + (c + c) ∉ B ∧
        (c + (c + c)) + (c + (c + c)) ∉ B ∧ c + c ≠ c + (c + c)) c hc0
  have heq : B = A := Finset.eq_of_subset_of_card_le hB (by rw [hA, hBcard])
  exact hne ((hdouble _ hc2 (heq ▸ hfour)).trans (hdouble _ hc3 (heq ▸ hsix)).symm)

/-- **Sparse order 13.** Every shifted threefold support at order 13 with at most half-full
fibers gives the join bound. The estimate uses only the support's size bound. -/
theorem band5_periodic_thirteen_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 13 ∣ leastPositive (S n) ∧
      Support 13 3 (rowResidues (S n) 13 ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ∀ c : ZMod 13, 2 * (windowFiber (S n) (leastPositive (S n)) 13 ⌊(4 / 21 : ℝ) * n⌋₊ c).card ≤
        leastPositive (S n) / 13) :
    P (4 / 21) ≤ 1 / 42 := by
  classical
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 13 ⌊(4 / 21 : ℝ) * n⌋₊
  obtain ⟨n, ⟨-, -, hS, -⟩, hAn⟩ := (hrow.and hA).exists
  rw [hAn] at hS
  by_cases hsmall : A.card ≤ 3
  · refine (profile_le_of_sparse (m := 3) hP.toIsProfile ht (by norm_num : 0 < 13) ?_).trans
      (by norm_num)
    exact (hrow.and hA).mono fun _ h => ⟨h.1.1, h.1.2.1, h.2.symm ▸ hsmall, h.1.2.2.2⟩
  have hcard : A.card = 4 := by have := hS.card; omega
  let D := A.filter fun c => c + c ∉ A
  by_cases hD2 : 2 ≤ D.card
  · obtain ⟨Z, hZD, hZcard⟩ := Finset.exists_subset_card_eq hD2
    have hZ (c : ZMod 13) (hc : c ∈ Z) : c ∈ A ∧ c + c ∉ A :=
      Finset.mem_filter.mp (hZD hc)
    refine (profile_le_of_halfStrips hP.toIsProfile ht hZ (by omega) ?_).trans ?_
    · exact (hrow.and hA).mono fun _ h => ⟨h.1.1, h.1.2.1, h.2, h.1.2.2.2⟩
    · norm_num [hcard, hZcard]
  obtain ⟨k, hk, hkabs⟩ := band5_thirteen_has_absent_double hS.zero_mem hcard
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hkabs (by simpa using hS.zero_mem)
  have hDk : ({k} : Finset (ZMod 13)) = D := Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hk, hkabs⟩)) (by simp; omega)
  have habs (c : ZMod 13) (hc : c ∈ A) (hcc : c + c ∉ A) : c = k := by
    have h : c ∈ D := Finset.mem_filter.mpr ⟨hc, hcc⟩
    simpa [← hDk] using h
  have hk' : k ∈ A.erase 0 := Finset.mem_erase.mpr ⟨hk0, hk⟩
  have hrest : ((A.erase 0).erase k).card = 2 := by
    have := Finset.card_erase_add_one hS.zero_mem
    have := Finset.card_erase_add_one hk'
    omega
  obtain ⟨i, j, hij, heq⟩ := Finset.card_eq_two.mp hrest
  have hi' : i ∈ (A.erase 0).erase k := by simp [heq]
  have hj' : j ∈ (A.erase 0).erase k := by simp [heq]
  have hi := Finset.mem_erase.mp (Finset.mem_erase.mp hi').2
  have hj := Finset.mem_erase.mp (Finset.mem_erase.mp hj').2
  have hi3 := band5_thirteen_absent_triple hS.zero_mem hcard habs hi.2 hi.1 (Finset.mem_erase.mp hi').1
  have hj3 := band5_thirteen_absent_triple hS.zero_mem hcard habs hj.2 hj.1 (Finset.mem_erase.mp hj').1
  have hAeq : A = {0, k, i, j} := by rw [← Finset.insert_erase hS.zero_mem, ← Finset.insert_erase hk', heq]
  refine profile_le_of_eventually_card_le hP.toIsProfile (C := 4) ?_
  filter_upwards [hrow, hA] with n hn hAn
  obtain ⟨hx, hdx, -, hfib⟩ := hn
  set x := leastPositive (S n)
  set E := ⌊(4 / 21 : ℝ) * n⌋₊
  let N (c : ZMod 13) := (labelMembers (S n) E 13 c).card
  have hpos (c : ZMod 13) (y : ℕ) (hy : y ∈ labelMembers (S n) E 13 c) : x ≤ y :=
    Nat.sInf_le ⟨(mem_labelMembers.mp hy).1, (mem_labelMembers.mp hy).2.2.1⟩
  have hnat : 36 * (13 * semigroupPrefixCard (S n) E) ≤ 58 * E + 144 * 13 := by
    rcases lt_or_ge E x with hxE | hxE
    · have hzero : semigroupPrefixCard (S n) E = 0 := by
        rw [← sum_labelMembers_card (e := 13)]
        exact Finset.sum_eq_zero fun c _ => Finset.card_eq_zero.mpr
          (Finset.eq_empty_of_forall_notMem fun y hy =>
            (not_le_of_gt hxE) ((hpos c y hy).trans (mem_labelMembers.mp hy).2.1))
      rw [hzero]
      omega
    have hcount : semigroupPrefixCard (S n) E = N 0 + N k + N i + N j := by
      rw [← sum_labelMembers_card (e := 13)]
      have hout (c : ZMod 13) (hc : c ∉ A) : N c = 0 :=
        Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun y hy => by
          obtain ⟨-, hyE, hyS, hyc⟩ := mem_labelMembers.mp hy
          exact hc (hAn ▸ hyc ▸ natCast_mem_rowResidues hyS hyE))
      change ∑ c, N c = _
      rw [← Finset.sum_subset (Finset.subset_univ A) (fun c _ hc => hout c hc), hAeq,
        Finset.sum_insert (by simp [hk0.symm, hi.1.symm, hj.1.symm]),
        Finset.sum_insert (by simp [(Finset.mem_erase.mp hi').1.symm, (Finset.mem_erase.mp hj').1.symm]),
        Finset.sum_pair hij]
      omega
    have hxS : x ∈ S n := leastPositive_mem hx
    have hs (c : ZMod 13) : 4 * (13 * N c) ≤ 2 * E - x + 52 := by
      have := card_labelMembers_le_strip hxS hx (by norm_num) hdx E (hpos c) (hfib c)
      rw [mul_assoc] at this
      change 4 * (13 * N c) ≤ _ at this
      omega
    have hdouble : 4 * (13 * N k) ≤ E + x + 52 := by
      have hmin (y : ℕ) (hy : y ∈ labelMembers (S n) E 13 k) : E - E / 2 ≤ y := by
        obtain ⟨-, -, hyS, hyk⟩ := mem_labelMembers.mp hy
        by_contra! hh
        have hcc := natCast_mem_rowResidues (x := 13) ((S n).add_mem hyS hyS) (show y + y ≤ E by omega)
        rw [hAn, Nat.cast_add, hyk] at hcc
        exact hkabs hcc
      have := card_labelMembers_le_strip hxS hx (by norm_num) hdx E hmin (hfib k)
      rw [mul_assoc] at this
      change 4 * (13 * N k) ≤ _ at this
      omega
    have htriple (c : ZMod 13) (hc : c + (c + c) ∉ A) : 12 * (13 * N c) ≤ 4 * E + 3 * x + 156 := by
      have hmin (y : ℕ) (hy : y ∈ labelMembers (S n) E 13 c) : E / 3 + 1 ≤ y := by
        obtain ⟨-, -, hyS, hyc⟩ := mem_labelMembers.mp hy
        by_contra! hh
        have hc' := natCast_mem_rowResidues (x := 13) ((S n).add_mem hyS ((S n).add_mem hyS hyS))
          (show y + (y + y) ≤ E by omega)
        rw [hAn, Nat.cast_add, Nat.cast_add, hyc] at hc'
        exact hc hc'
      have := card_labelMembers_le_strip hxS hx (by norm_num) hdx E hmin (hfib c)
      rw [mul_assoc] at this
      change 4 * (13 * N c) ≤ _ at this
      have hE : 0 < E := hx.trans_le hxE
      omega
    have h0 := hs 0
    have h1 := hs k
    have h2 := hs i
    have h3 := hs j
    have hti := htriple i hi3
    have htj := htriple j hj3
    rw [hcount]
    simp only [Nat.mul_add]
    omega
  have hreal : (36 : ℝ) * (13 * semigroupPrefixCard (S n) E) ≤ 58 * E + 144 * 13 := by exact_mod_cast hnat
  have hE : (E : ℝ) ≤ (4 / 21 : ℝ) * n := Nat.floor_le (by positivity)
  linarith [Nat.cast_nonneg (α := ℝ) n]

end Erdos361
