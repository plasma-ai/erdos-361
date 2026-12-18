module

public import Erdos361.Exact.FifthProfileShiftZero
public import Erdos361.UpperBound.Outer.LowBands.Band5Join
import Erdos361.UpperBound.Outer.LowBands.Band5LevRows
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Strict exclusion of a shifted quotient with at most two labels -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The nonzero class has an absent double. A density over half
its available span gives a tail at the order of the quotient. -/
theorem fifth_profile_shift_two_labels (D : FifthProfileData U S P a s) (ha : a ≤ 5 / 42)
    {e : ℕ} (he : e = 6 ∨ e = 8 ∨ e = 9) (hn : ∀ᶠ n : ℕ in U, e ∣ n) {q : ZMod e}
    (hrow : ∀ᶠ n : ℕ in U, e ∣ leastPositive (S n) ∧
      q ∈ rowResidues (S n) e ⌊(4 / 21 : ℝ) * n⌋₊ ∧
      (rowResidues (S n) e ⌊(4 / 21 : ℝ) * n⌋₊).card ≤ 2 ∧
      ¬ WordSum (rowResidues (S n) e ⌊(4 / 21 : ℝ) * n⌋₊) 3 ((n : ZMod e) - (q + q))) :
    False := by
  have hP := D.hP
  have hd : 0 < e := by omega
  let : NeZero e := ⟨hd.ne'⟩
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) e ⌊(4 / 21 : ℝ) * n⌋₊
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht e
  have hb := hn.mono fun n h => (ZMod.natCast_eq_zero_iff n e).mpr h
  obtain ⟨n, ⟨-, hr, hcard, hW⟩, hAn, hbn⟩ := (hrow.and (hA.and hb)).exists
  rw [hAn] at hr hcard hW
  rw [hbn, zero_sub] at hW
  have hzero : 0 ∈ A := hAn ▸ zero_mem_rowResidues _ _ _
  have hrr0 : q + q ≠ 0 := fun h => hW ⟨[], by simp, by simp, by simp [h]⟩
  have hr0 : q ≠ 0 := fun h => hrr0 (by rw [h, add_zero])
  have hsub : A ⊆ {0, q} := by
    have heq : ({0, q} : Finset (ZMod e)) = A := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hzero (Finset.singleton_subset_iff.mpr hr))
      (by rw [Finset.card_pair (Ne.symm hr0)]; exact hcard)
    exact heq.ge
  have hdiv := hrow.mono fun _ h => h.1
  have hrows := packingRows_of_profile hP hd ht (by linarith : a ≤ 4 / 21) hdiv hL hA hb
  have hsum := (sum_labelMass hP.toIsProfile hL).symm.trans (sum_eq_of_twoLabels hrows hsub hr0)
  have h0 : 2 * μ 0 ≤ 4 / 21 := by
    by_contra! h
    have hz := hrows.zero h [] (by simp) (by simp)
    norm_num at hz
    linarith
  have hq : 1 / 21 < μ q := by
    rcases he with rfl | rfl | rfl
    · have hcut := fifth_profile_six_zero D hdiv hL
      push_cast at hsum
      linarith [D.hj]
    · push_cast at hsum
      linarith [D.hj]
    · push_cast at hsum
      linarith [D.hj]
  have hμ : 0 < μ q := by linarith
  have hrr : q + q ∉ A := by
    intro hin
    rcases Finset.mem_insert.mp (hsub hin) with h | h
    · exact hrr0 h
    · exact hr0 (by simpa using Finset.mem_singleton.mp h)
  have hclos := closure_cost_le hP hd ht hL hA ![q, q]
    (fun i => by fin_cases i <;> exact hr) (by simpa [Fin.sum_univ_two] using hrr)
  have hκ : labelCostScale (4 / 21) μ lam q = lam q := ite_eq_left hμ
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hκ] at hclos
  have hhit : e • q = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have htail := spanDensePackingLevRow_of_profile hP hd ht hdiv hL hA hb hμ
    (by linarith : 4 / 21 - lam q ≤ 2 / 21) (by linarith) (h := e) (by omega)
    (by
      intro w hw _
      have h4 : (4 : ℝ) ≤ e := by exact_mod_cast (show 4 ≤ e by omega)
      linarith [mul_nonneg (sub_nonneg.mpr h4) (hμ.le.trans hw)])
    [] (by simp) (by rw [List.sum_nil, add_zero, hhit])
  rcases he with rfl | rfl | rfl <;> norm_num at htail hsum <;> linarith [D.hj]

/-- At the quotient six, aperiodicity already leaves at most two labels. -/
theorem fifth_profile_shift_six (D : FifthProfileData U S P a s) (_hg : FifthGcd U S (4 / 21))
    (ha : a ≤ 5 / 42) {d : ℕ} {r : ZMod d} (hc : Band5ShiftedCase U S d 6 r) :
    FifthProfileTwo U S := by
  have hn := D.hd.mono fun _ h => (by norm_num : 6 ∣ 420).trans h
  exfalso
  refine fifth_profile_shift_two_labels D ha (Or.inl rfl) hn (q := ZMod.cast r) ?_
  filter_upwards [hc.row] with n h
  have := h.2.2.1.card
  exact ⟨h.1, h.2.1, by omega, h.2.2.2⟩

end Erdos361.Reciprocal
