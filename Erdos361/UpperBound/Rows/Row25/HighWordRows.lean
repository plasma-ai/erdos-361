module

public import Erdos361.Certificates.Row25High.Word
public import Erdos361.UpperBound.Rows.Row25.HighDonorRows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row25.HighMixedRows
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Soundness of the checked donor word rows -/

@[expose] public section

open Filter

namespace Erdos361.Row25

open Shared
open Certificates.Row25High

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- A checked donor word bounds the full word and its componentwise half. -/
theorem high_donor_word_row (hP : StandingProfile U S P a)
    (h4620 : ∀ᶠ n in U, 4620 ∣ n) {c : Cell} (hc : c.Contains s a)
    (ha : 0 < a) (hsize : c.size = 2 ∨ c.size = 3 ∨ c.size = 4) (hsa : (c.size : ℝ) * a ≤ s)
    (hz₀ : (0 : ℝ) < c.zLo) (hz₁ : (0 : ℝ) < c.zHi)
    {i d k : ℕ} {w : ℝ} {ρ : ZMod d} {word alloc : List ℕ} {half : Bool} {cap : ℚ}
    (D : HighDonor U S P a (s - (i : ℝ) * a) w d k ρ)
    (hp : 0 < P (s - (i : ℝ) * a)) (hcheck : donorWordOK c i d k word alloc half cap = true) :
    ∑ j ∈ Finset.range c.size,
      (wordCoefficient half word j : ℝ) * windowMass P a (s - (j : ℝ) * a) ≤ (cap : ℝ) := by
  simp only [donorWordOK, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨hi, hd, hlen, -, hn, hcopies, hcap⟩, hword⟩, h₀⟩, h₁⟩, h₂⟩, h₃⟩ := hcheck
  let n₀ := countAt word 0
  let n₁ := countAt word 1
  let n₂ := countAt word 2
  let n₃ := countAt word 3
  let slot : Fin (n₀ + n₁ + n₂ + n₃) → Fin 4 :=
    Fin.append (Fin.append (Fin.append (fun _ => 0) (fun _ => 1)) (fun _ => 2)) (fun _ => 3)
  let v (j : Fin (n₀ + n₁ + n₂ + n₃)) : ℝ := s - (slot j).val * a
  let f (j : Fin (n₀ + n₁ + n₂ + n₃)) : ℕ := countAt alloc (slot j).val
  let t := s - (i : ℝ) * a
  have ht : 0 ≤ t := ha.le.trans (high_slot_ge hc ha.le hsa hi)
  have hnofour : c.size ≤ 3 → n₃ = 0 := fun h =>
    List.getD_eq_default _ _ (by omega)
  have hslot (j : Fin (n₀ + n₁ + n₂ + n₃)) : (slot j).val < c.size := by
    refine Fin.addCases (motive := fun j => (slot j).val < c.size) (fun y => ?_) (fun y => ?_) j
    · refine Fin.addCases (motive := fun y => (slot (Fin.castAdd n₃ y)).val < c.size)
        (fun z => ?_) (fun z => ?_) y
      · refine Fin.addCases
          (motive := fun z => (slot (Fin.castAdd n₃ (Fin.castAdd n₂ z))).val < c.size)
          (fun _ => ?_) (fun _ => ?_) z <;> simp [slot] <;> omega
      · simp only [slot, Fin.append_left, Fin.append_right]
        change 2 < c.size
        by_contra! h
        have hn₂ : n₂ = 0 := List.getD_eq_default _ _ (by omega)
        have hz := z.isLt
        omega
    · simp only [slot, Fin.append_right]
      change 3 < c.size
      by_contra! h
      have hn₃ := hnofour (by omega)
      have hy := y.isLt
      omega
  have hv (j : Fin (n₀ + n₁ + n₂ + n₃)) : 0 ≤ v j :=
    ha.le.trans (high_slot_ge hc ha.le hsa (hslot j))
  have hbudget : ∑ j, v j < 1 + a := by
    have hb := Cell.affine_lt hword hc hz₀ hz₁
    push_cast [Affine.val, wordLength, wordIndex] at hb
    simp [v, slot, Fin.sum_univ_add, nsmul_eq_mul, n₀, n₁, n₂, n₃]
    linarith only [hb]
  have hcopies' : 2 * k + 1 ≤ ∑ j, f j := by
    simpa [f, slot, Fin.sum_univ_add, nsmul_eq_mul, n₀, n₁, n₂, n₃, donorCopies] using hcopies
  have halloc (j n : ℕ) (h : allocationOK c i j n = true) : (n : ℝ) * t ≤ s - (j : ℝ) * a := by
    have ht := Cell.affine_le h hc hz₀ hz₁
    push_cast [allocationOK, Affine.val] at ht
    dsimp [t]
    linarith only [ht]
  have hfin (j : Fin 4) (hj : j.val < c.size) :
      (countAt alloc j.val : ℝ) * t ≤ s - (j.val : ℝ) * a := by
    fin_cases j
    · exact halloc 0 _ h₀
    · exact halloc 1 _ h₁
    · exact halloc 2 _ h₂
    · change 3 < c.size at hj
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h₃
      exact halloc 3 _ (h₃.resolve_left (by omega))
  have hle := D.word_le hP h4620 ha ht hp hd (h := n₀ + n₁ + n₂ + n₃) hn hv hbudget f
    (fun j => hfin (slot j) (hslot j)) hcopies'
  let m (j : ℕ) := windowMass P a (s - (j : ℝ) * a)
  have hfull : ∑ j ∈ Finset.range c.size, (countAt word j : ℝ) * m j ≤ a := by
    have hfull' : (n₀ : ℝ) * m 0 + (n₁ : ℝ) * m 1 + (n₂ : ℝ) * m 2 + (n₃ : ℝ) * m 3 ≤ a := by
      simpa [v, m, slot, Fin.sum_univ_add, nsmul_eq_mul] using hle
    rcases hsize with h | h | h
    · have hn₂ : n₂ = 0 := List.getD_eq_default _ _ (by omega)
      have hn₃ : n₃ = 0 := hnofour (by omega)
      simpa [h, Finset.sum_range_succ, hn₂, hn₃, n₀, n₁] using hfull'
    · have hn₃ : n₃ = 0 := hnofour (by omega)
      simpa [h, Finset.sum_range_succ, hn₃, n₀, n₁, n₂] using hfull'
    · simpa [h, Finset.sum_range_succ, n₀, n₁, n₂, n₃] using hfull'
  have haHi := high_scale_le hc hz₁.le
  cases half
  · simp [wordCoefficient] at hcap ⊢
    exact hfull.trans (haHi.trans (by exact_mod_cast hcap))
  · simp [wordCoefficient] at hcap ⊢
    have hhalf : 2 * (∑ j ∈ Finset.range c.size, ((countAt word j / 2 : ℕ) : ℝ) * m j) ≤ a := by
      rw [Finset.mul_sum]
      apply le_trans (Finset.sum_le_sum fun j _ => ?_) hfull
      have hcount : (2 : ℝ) * ((countAt word j / 2 : ℕ) : ℝ) ≤ countAt word j := by
        exact_mod_cast (show 2 * (countAt word j / 2) ≤ countAt word j by omega)
      have hm : 0 ≤ m j :=
        ((windowMassBounds U S P _ a hP.toIsProfile (leastPositive_actualPeriod hP ha)).2.2 _).1
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcount hm
    have hcap' : (c.scaleHi : ℝ) / 2 ≤ cap := by exact_mod_cast hcap
    linarith only [hhalf, hcap', haHi]

end Erdos361.Row25
