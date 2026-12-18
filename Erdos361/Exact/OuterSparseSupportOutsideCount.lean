module

public import Erdos361.Exact.OuterSparseSupportData
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Outer.Bands.TopReserveFiber
import Erdos361.UpperBound.Outer.LowBands.Quotient
import Mathlib.Tactic.Linarith

/-! # Four labels projecting to three at a sparse missing divisor -/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem outside_pair_count {S : AddSubmonoid ℕ} {E d : ℕ} (hd : 0 < d)
    (i j : ZMod d)
    (hsum : ∀ y ∈ labelMembers S E d i, ∀ z ∈ labelMembers S E d j, E < y + z) :
    d * ((labelMembers S E d i).card + (labelMembers S E d j).card) ≤ E + 2 * d := by
  classical
  have hmin (r : ZMod d) : ∃ L, L ≤ E ∧ (L = E ∨ L ∈ labelMembers S E d r) ∧
      d * (labelMembers S E d r).card ≤ E - L + d := by
    rcases (labelMembers S E d r).eq_empty_or_nonempty with h | h
    · exact ⟨E, le_rfl, Or.inl rfl, by simp [h]⟩
    obtain ⟨L, hL, hle⟩ := (labelMembers S E d r).exists_min_image id h
    exact ⟨L, (mem_labelMembers.mp hL).2.1, Or.inr hL,
      card_mul_le_of_same_label hd _ r fun y hy => ⟨hle y hy, (mem_labelMembers.mp hy).2.1,
        (mem_labelMembers.mp hy).2.2.2⟩⟩
  obtain ⟨L, hLE, hL, hi⟩ := hmin i
  obtain ⟨M, hME, hM, hj⟩ := hmin j
  have hLM : E ≤ L + M := by
    rcases hL with rfl | hL
    · omega
    rcases hM with rfl | hM
    · omega
    exact (hsum L hL M hM).le
  rw [Nat.mul_add]
  omega

/-- The two labels over zero share the sparse bound at order `e`. The two remaining
labels have distinct nonzero images, so their occupied lengths sum to at most `E`. -/
theorem outer_sparse_outside_count {S : AddSubmonoid ℕ} {n x E d e k : ℕ}
    (hx : 0 < x) (hxmin : ∀ z ∈ S, 0 < z → x ≤ z) (hdx : d ∣ x)
    (hen : ¬ e ∣ n) (he' : e < 2 * k - 2) (hed : e ∣ d)
    (hsp : SparsePhases S n x E (2 * k - 2))
    (hd : (rowResidues S d E).card = 4) (he : (rowResidues S e E).card = 3)
    (hr : ∃ r ∈ rowResidues S d E, r ≠ 0 ∧ (r.cast : ZMod e) = 0)
    (hsum : ∀ y z : ℕ, y ∈ S → z ∈ S → y ≤ E → z ≤ E → (y : ZMod e) ≠ 0 →
      (z : ZMod e) ≠ 0 → (y : ZMod e) ≠ z → E < y + z) :
    2 * e * d * semigroupPrefixCard S E ≤ (2 * e + d) * E + 4 * e * d := by
  classical
  obtain ⟨r, hr, hr0, hrc⟩ := hr
  have hdpos := Nat.pos_of_dvd_of_pos hdx hx
  have hepos := Nat.pos_of_dvd_of_pos hed hdpos
  have h0 := zero_mem_rowResidues S d E
  have hr' := Finset.mem_erase.mpr ⟨hr0, hr⟩
  have hcard : (((rowResidues S d E).erase 0).erase r).card = 2 := by
    rw [Finset.card_erase_of_mem hr', Finset.card_erase_of_mem h0, hd]
  obtain ⟨i, j, -, hij⟩ := Finset.card_eq_two.mp hcard
  have hrow : rowResidues S d E = {0, r, i, j} := by
    rw [← hij, Finset.insert_erase hr', Finset.insert_erase h0]
  rw [← image_cast_rowResidues hed, hrow] at he
  simp only [Finset.image_insert, Finset.image_singleton, ZMod.cast_zero, hrc,
    Finset.insert_idem] at he
  have hn : 0 ∉ ({i.cast, j.cast} : Finset (ZMod e)) := by
    intro h
    rw [Finset.card_insert_of_mem h] at he
    exact (by decide : ¬ 3 ≤ 2) (he.symm.le.trans Finset.card_le_two)
  rw [Finset.card_insert_of_notMem hn] at he
  have hij' : (i.cast : ZMod e) ≠ j.cast := Finset.card_pair_eq_two_iff.mp (by omega)
  have hpair := outside_pair_count (S := S) (E := E) hdpos i j (by
    intro y hy z hz
    obtain ⟨-, hyE, hyS, hyi⟩ := mem_labelMembers.mp hy
    obtain ⟨-, hzE, hzS, hzj⟩ := mem_labelMembers.mp hz
    apply hsum y z hyS hzS hyE hzE
    · rw [← ZMod.cast_natCast hed, hyi]
      exact fun h => hn (Finset.mem_insert.mpr (Or.inl h.symm))
    · rw [← ZMod.cast_natCast hed, hzj]
      exact fun h => hn (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h.symm)))
    · rw [← ZMod.cast_natCast hed y, ← ZMod.cast_natCast hed z, hyi, hzj]
      exact hij')
  have hcount : semigroupPrefixCard S E ≤ (labelMembers S E e 0).card +
      ((labelMembers S E d i).card + (labelMembers S E d j).card) := by
    unfold semigroupPrefixCard
    refine (Finset.card_le_card ?_).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    intro y hy
    obtain ⟨hyI, hyS⟩ := Finset.mem_filter.mp hy
    obtain ⟨hy1, hyE⟩ := Finset.mem_Icc.mp hyI
    have hyc := natCast_mem_rowResidues (x := d) hyS hyE
    rw [hrow] at hyc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyc
    simp only [Finset.mem_union, mem_labelMembers, hy1, hyE, hyS, true_and]
    rw [← ZMod.cast_natCast hed y]
    rcases hyc with h | h | h | h
    · exact Or.inl (by rw [h, ZMod.cast_zero])
    · exact Or.inl (by rw [h, hrc])
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hz := two_mul_labelMembers_le_of_sparsePhases hx hxmin hepos (hed.trans hdx)
    hen he' hsp (0 : ZMod e)
  linarith only [Nat.mul_le_mul_left d hz, Nat.mul_le_mul_left (2 * e) hpair,
    Nat.mul_le_mul_left (2 * e * d) hcount]

end Erdos361.Reciprocal
