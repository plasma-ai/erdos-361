module

public import Erdos361.UpperBound.General.HalfWord
import Mathlib.Tactic.NormNum

/-! # The fourfold top rank on multiples of 420 -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row19

/-- Complementary reflection caps the rank at `e / 4` for even `e`, or at
`(e + 1) / 4` for odd `e`, using the natural number quotient. -/
def fourfoldTopRankCap (e : ℕ) : ℕ :=
  (e + e % 2) / 4

/-- Every order that can omit a target on the class of `420` has normalized fourfold rank
at most `3/11`. Orders at least `11` satisfy this by the unrounded bound. -/
theorem fourfoldTopRankCap_le {e : ℕ} (he : 0 < e) (hd : ¬ e ∣ 420) :
    11 * fourfoldTopRankCap e ≤ 3 * e := by
  have hfloor := Nat.div_mul_le_self (e + e % 2) 4
  by_cases hlarge : 11 ≤ e
  · unfold fourfoldTopRankCap
    omega
  by_cases hpar : e % 2 = 0
  · unfold fourfoldTopRankCap
    omega
  have hsmall : e = 1 ∨ e = 3 ∨ e = 5 ∨ e = 7 ∨ e = 9 := by omega
  rcases hsmall with rfl | rfl | rfl | rfl | rfl
  · exact (hd (by norm_num)).elim
  · exact (hd (by norm_num)).elim
  · exact (hd (by norm_num)).elim
  · exact (hd (by norm_num)).elim
  · norm_num [fourfoldTopRankCap]

/-- The fourfold window projection has an order where the target is nonzero, with the
parity-sensitive rank bound and the corresponding bound on the original phase count. -/
theorem fourfoldWindowTopRank {S : AddSubmonoid ℕ} {n x E : ℕ}
    (hxS : x ∈ S) (hx : 0 < x) (hn : n ∉ S) (h420 : 420 ∣ n)
    (hbudget : 4 * E + 1 ≤ n + x) :
    ∃ e : ℕ, 0 < e ∧ e ∣ x ∧ ¬ e ∣ n ∧
      let A := (rowResidues S x E).image (ZMod.cast : ZMod x → ZMod e)
      A.card ≤ fourfoldTopRankCap e ∧
      11 * A.card ≤ 3 * e ∧
      (rowResidues S x E).card ≤ A.card * (x / e) := by
  classical
  obtain ⟨e, he, hex, hne, h0, _, _, hlo, hhi, _, hcard, _⟩ :=
    halfWordWindowCap (U := E) (V := E) (m := 1) hxS hx hn (by decide) le_rfl (by omega)
  let A := (rowResidues S x E).image (ZMod.cast : ZMod x → ZMod e)
  let X := A + A
  have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hlow : 1 + (A.card + A.card - 2) ≤ X.card := by
    simpa [A, X, Fin.sum_univ_one] using hlo
  have hhigh : 2 * X.card + halfWordFixedPointCorrection e n ≤ e := by
    simpa [A, X, Fin.sum_univ_one] using hhi
  have h4 : 4 * A.card ≤ e + e % 2 := by
    have hnEven : Even n := even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 420).trans h420)
    by_cases hpar : e % 2 = 0
    · have heEven : Even e := even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero hpar)
      have hnot : ¬ Odd e := Nat.not_odd_iff_even.mpr heEven
      simp [halfWordFixedPointCorrection, hnot, hnEven] at hhigh
      omega
    · have heOdd : Odd e := Nat.not_even_iff_odd.mp (fun heEven =>
        hpar (Nat.mod_eq_zero_of_dvd (even_iff_two_dvd.mp heEven)))
      simp [halfWordFixedPointCorrection, heOdd] at hhigh
      omega
  have hrank : A.card ≤ fourfoldTopRankCap e := by
    unfold fourfoldTopRankCap
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by omega)
  have hcap := fourfoldTopRankCap_le he (fun hd => hne (hd.trans h420))
  exact ⟨e, he, hex, hne, hrank, (Nat.mul_le_mul_left 11 hrank).trans hcap, hcard⟩

end Erdos361.Row19
