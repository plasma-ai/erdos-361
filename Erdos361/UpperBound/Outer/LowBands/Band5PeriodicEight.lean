module

public import Erdos361.UpperBound.Outer.LowBands.Band5ShiftedSmall
import Erdos361.UpperBound.Outer.LowBands.HalfStripsExact
import Erdos361.UpperBound.Outer.LowBands.PrimeBranch
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith

/-! # A missing shifted quotient of order eight

In this quotient the target is four and the projected majority label is zero. The nonzero
labels are odd and their doubles are absent. The zero label starts at the least positive
member and each of the at most two other labels starts above half the cutoff. The exact
half-strip count for these three intervals gives the join bound.
-/

@[expose] public section

open Filter

namespace Erdos361

open Certificates.LowBandsDense

private theorem band5_eight_absent_doubles {A : Finset (ZMod 8)} {r : ZMod 8} (hr : r ∈ A)
    (hmiss : ¬ WordSum A 3 (4 - (r + r))) :
    ∀ c ∈ A, c ≠ 0 → c + c ∉ A := by
  have hfour := (band5_eight_shifted_labels hr hmiss).2
  intro c hc hc0 hcc
  have hcc0 : c + c ≠ 0 := by
    intro h
    have := (by decide : ∀ z : ZMod 8, z + z = 0 → (4 : ℕ) • z = 0) c h
    rw [hfour c hc hc0] at this
    contradiction
  have := (by decide : ∀ z : ZMod 8, (4 : ℕ) • (z + z) = 0) c
  rw [hfour (c + c) hcc hcc0] at this
  contradiction

/-- **Missing shifted quotient 8 with sparse fibers.** Aperiodicity and shifted omission
force both nonzero labels to have absent doubles, and their exact half strips fit. -/
theorem band5_periodic_eight_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hn : ∀ᶠ n : ℕ in U, 4 ∣ n ∧ ¬ 8 ∣ n) {r : ZMod 8}
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 8 ∣ leastPositive (S n) ∧
      r ∈ rowResidues (S n) 8 ⌊(4 / 21 : ℝ) * n⌋₊ ∧
      Support 8 3 (rowResidues (S n) 8 ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) 8 ⌊(4 / 21 : ℝ) * n⌋₊) 3 ((n : ZMod 8) - (r + r)))
    (hhalf : ∀ᶠ n : ℕ in U, ∀ c : ZMod 8,
      2 * (windowFiber (S n) (leastPositive (S n)) 8 ⌊(4 / 21 : ℝ) * n⌋₊ c).card ≤
        leastPositive (S n) / 8) :
    P (4 / 21) ≤ 1 / 42 := by
  refine profile_le_of_eventually_card_le hP.toIsProfile (C := 3) ?_
  filter_upwards [hn, hrow, hhalf] with n hn hrow hfib
  obtain ⟨hx, hdx, hr, hS, hW⟩ := hrow
  set x := leastPositive (S n)
  set E := ⌊(4 / 21 : ℝ) * n⌋₊
  set A := rowResidues (S n) 8 E
  have hb : (n : ZMod 8) = 4 := by
    rw [← ZMod.natCast_mod, show n % 8 = 4 by omega]
    norm_num
  have habs := band5_eight_absent_doubles hr (by rwa [← hb])
  have hxS : x ∈ S n := leastPositive_mem hx
  have hpos (c : ZMod 8) (y : ℕ) (hy : y ∈ labelMembers (S n) E 8 c) : x ≤ y :=
    Nat.sInf_le ⟨(mem_labelMembers.mp hy).1, (mem_labelMembers.mp hy).2.2.1⟩
  have hnat : 2 * (8 * semigroupPrefixCard (S n) E) ≤ 2 * E + 48 := by
    rcases lt_or_ge E x with hxE | hxE
    · have hzero : semigroupPrefixCard (S n) E = 0 := by
        rw [← sum_labelMembers_card (e := 8)]
        exact Finset.sum_eq_zero fun c _ => Finset.card_eq_zero.mpr
          (Finset.eq_empty_of_forall_notMem fun y hy =>
            (not_le_of_gt hxE) ((hpos c y hy).trans (mem_labelMembers.mp hy).2.1))
      rw [hzero]
      omega
    -- Zero starts at the least positive member. An absent double moves a nonzero
    -- label above half the cutoff.
    have hzero := card_labelMembers_le_exact_halfStrip hxS hx (by norm_num) hdx (hpos 0) (hfib 0)
    have hother (c : ZMod 8) (hc : c ∈ A.erase 0) :
        2 * (8 * (labelMembers (S n) E 8 c).card) ≤ halfStripLength x (E / 2) + 16 := by
      have hmin (y : ℕ) (hy : y ∈ labelMembers (S n) E 8 c) : E - E / 2 ≤ y := by
        obtain ⟨-, -, hyS, hyc⟩ := mem_labelMembers.mp hy
        by_contra! hh
        have hcc := natCast_mem_rowResidues (x := 8) ((S n).add_mem hyS hyS) (show y + y ≤ E by omega)
        rw [Nat.cast_add, hyc] at hcc
        exact habs c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc) hcc
      have h := card_labelMembers_le_exact_halfStrip hxS hx (by norm_num) hdx hmin (hfib c)
      rwa [show E - (E - E / 2) = E / 2 by omega] at h
    have hAcard : (A.erase 0).card ≤ 2 := by
      have := Finset.card_erase_add_one hS.zero_mem
      have := hS.card
      omega
    have hotherSum := Finset.sum_le_sum hother
    rw [Finset.sum_const, smul_eq_mul] at hotherSum
    have hcap := Nat.mul_le_mul_right (halfStripLength x (E / 2) + 16) hAcard
    have hcount : semigroupPrefixCard (S n) E = (labelMembers (S n) E 8 0).card +
        ∑ c ∈ A.erase 0, (labelMembers (S n) E 8 c).card := by
      rw [← sum_labelMembers_card (e := 8)]
      have hout (c : ZMod 8) (hc : c ∉ A) : (labelMembers (S n) E 8 c).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun y hy => by
          obtain ⟨-, hyE, hyS, hyc⟩ := mem_labelMembers.mp hy
          exact hc (hyc ▸ natCast_mem_rowResidues hyS hyE))
      rw [← Finset.sum_subset (Finset.subset_univ A) (fun c _ hc => hout c hc)]
      nth_rw 1 [← Finset.insert_erase hS.zero_mem]
      rw [Finset.sum_insert (Finset.notMem_erase 0 (A : Finset (ZMod 8)))]
    have hstrip := halfStripLength_sub_add_twice_half_le hx hxE
    rw [hcount, Nat.mul_add, Nat.mul_add, Finset.mul_sum, Finset.mul_sum]
    omega
  have hreal : (2 : ℝ) * (8 * semigroupPrefixCard (S n) E) ≤ 2 * E + 48 := by exact_mod_cast hnat
  have hE : (E : ℝ) ≤ (4 / 21 : ℝ) * n := Nat.floor_le (by positivity)
  linarith

/-- At a dividing shifted quotient of order at least eight with at most two labels, the
zero-class conductor and the absent double cap each label at half the cutoff. -/
theorem band5_dividing_twoLabels_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (ha : a ≤ 4 / 21)
    {e : ℕ} (he : 8 ≤ e) (hn : ∀ᶠ n : ℕ in U, e ∣ n) {r : ZMod e}
    (hrow : ∀ᶠ n : ℕ in U, e ∣ leastPositive (S n) ∧
      r ∈ rowResidues (S n) e ⌊(4 / 21 : ℝ) * n⌋₊ ∧
      (rowResidues (S n) e ⌊(4 / 21 : ℝ) * n⌋₊).card ≤ 2 ∧
      ¬ WordSum (rowResidues (S n) e ⌊(4 / 21 : ℝ) * n⌋₊) 3 ((n : ZMod e) - (r + r))) :
    P (4 / 21) ≤ 1 / 42 := by
  have he0 : 0 < e := by omega
  let : NeZero e := ⟨he0.ne'⟩
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) e ⌊(4 / 21 : ℝ) * n⌋₊
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht e
  have hb := hn.mono fun n h => (ZMod.natCast_eq_zero_iff n e).mpr h
  obtain ⟨n, ⟨-, hr, hcard, hW⟩, hAn, hbn⟩ := (hrow.and (hA.and hb)).exists
  rw [hAn] at hr hcard hW
  rw [hbn, zero_sub] at hW
  have h0 : 0 ∈ A := hAn ▸ zero_mem_rowResidues _ _ _
  have hrr0 : r + r ≠ 0 := fun h => hW ⟨[], by simp, by simp, by simp [h]⟩
  have hr0 : r ≠ 0 := fun h => hrr0 (by rw [h, add_zero])
  have hsub : A ⊆ {0, r} := by
    have heq : ({0, r} : Finset (ZMod e)) = A := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr hr))
      (by rw [Finset.card_pair (Ne.symm hr0)]; exact hcard)
    exact heq.ge
  have hrows := packingRows_of_profile hP he0 ht ha (hrow.mono fun _ h => h.1) hL hA hb
  have hzero : 2 * μ 0 ≤ 4 / 21 := by
    by_contra! h
    have hz := hrows.zero h [] (by simp) (by simp)
    norm_num at hz
    linarith
  have hrr : r + r ∉ A := by
    intro hin
    rcases Finset.mem_insert.mp (hsub hin) with h | h
    · exact hrr0 h
    · exact hr0 (by simpa using Finset.mem_singleton.mp h)
  have hrμ := hrows.closure [r, r] (by simp [hr]) (by simpa using hrr)
  norm_num at hrμ
  have hsum := (sum_labelMass hP.toIsProfile hL).symm.trans (sum_eq_of_twoLabels hrows hsub hr0)
  have heR : (8 : ℝ) ≤ e := by exact_mod_cast he
  by_contra! h
  have hmul := mul_le_mul_of_nonneg_right heR (by linarith : 0 ≤ P (4 / 21))
  linarith

private theorem band5_eight_zero_has_three_word :
    ∀ i j r : ZMod 8, i ≠ 0 → j ≠ 0 → i ≠ j → r ∈ [0, i, j] →
      -(r + r) ∈ ([0, i, j] : List (ZMod 8)).flatMap
        (fun x => [0, i, j].flatMap fun y => [0, i, j].map fun z => x + y + z) := by
  decide +kernel

/-- **Order 8 dividing the target.** Three occupied labels always hit the shifted target, so
at most two labels survive and the dividing two-label estimate applies. -/
theorem band5_periodic_eight_dividing_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (ha : a ≤ 4 / 21)
    (hn : ∀ᶠ n : ℕ in U, 8 ∣ n) {r : ZMod 8}
    (hrow : ∀ᶠ n : ℕ in U, 8 ∣ leastPositive (S n) ∧
      r ∈ rowResidues (S n) 8 ⌊(4 / 21 : ℝ) * n⌋₊ ∧
      Support 8 3 (rowResidues (S n) 8 ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) 8 ⌊(4 / 21 : ℝ) * n⌋₊) 3 ((n : ZMod 8) - (r + r))) :
    P (4 / 21) ≤ 1 / 42 := by
  refine band5_dividing_twoLabels_le hP ha (by norm_num) hn (r := r) ?_
  filter_upwards [hn, hrow] with n hn hrow
  obtain ⟨hdx, hr, hS, hW⟩ := hrow
  refine ⟨hdx, hr, ?_, hW⟩
  by_contra! hcard
  have hcard3 : (rowResidues (S n) 8 ⌊(4 / 21 : ℝ) * n⌋₊).card = 3 := by have := hS.card; omega
  set A := rowResidues (S n) 8 ⌊(4 / 21 : ℝ) * n⌋₊
  have h0 : (0 : ZMod 8) ∈ A := hS.zero_mem
  have hAE : (A.erase 0).card = 2 := by have := Finset.card_erase_add_one h0; omega
  obtain ⟨i, j, hij, hpair⟩ := Finset.card_eq_two.mp hAE
  have hi0 := Finset.ne_of_mem_erase (show i ∈ A.erase 0 by simp [hpair])
  have hj0 := Finset.ne_of_mem_erase (show j ∈ A.erase 0 by simp [hpair])
  have hAeq : A = {0, i, j} := by rw [← Finset.insert_erase h0, hpair]
  have hhit := band5_eight_zero_has_three_word i j r hi0 hj0 hij (by simpa [hAeq] using hr)
  simp only [List.mem_flatMap, List.mem_map] at hhit
  obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ := hhit
  have hmem (q : ZMod 8) (hq : q ∈ [0, i, j]) : q ∈ A := by simpa [hAeq] using hq
  apply hW
  rw [(ZMod.natCast_eq_zero_iff n 8).mpr hn, zero_sub]
  exact ⟨[x, y, z], by simp, by simp [hmem x hx, hmem y hy, hmem z hz], by
    simpa [add_assoc] using hxyz⟩

end Erdos361
