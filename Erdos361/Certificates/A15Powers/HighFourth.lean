module

public import Erdos361.Certificates.A15Powers.Sound

/-! # Literal width checks for the exceptional order in the fourth high strip -/

@[expose] public section

namespace Erdos361.Certificates.A15Powers

private theorem growthRanks_checked : ∀ (e : Fin 36) (r : Fin 5), 0 < e.val →
    ¬ e.val ∣ 420 → 8 * r.val ≤ e.val + 4 →
    (e.val = 13 ∧ r.val = 2) ∨ 36 * r.val ≤ 5 * e.val := by decide +kernel

/-- The aperiodic doubled rank gives the ratio `5/36` except for rank two
at order thirteen. -/
theorem highFourth_rank {e r : ℕ} (he : 0 < e) (hclass : ¬ e ∣ 420)
    (hr : 8 * r ≤ e + 4) : (e = 13 ∧ r = 2) ∨ 36 * r ≤ 5 * e := by
  by_cases h : e < 36
  · exact growthRanks_checked ⟨e, h⟩ ⟨r, by omega⟩ he hclass hr
  · exact Or.inr (by omega)

/-- Periodicity gives unshortened tails at all arities. The cutoff `2S/5`
encloses the shifted sample throughout the fourth high strip. -/
def highFourthGate (b : ℕ) : Gate :=
  ⟨13, b, 7, 13, NQ.ofFrac 921 15400, NQ.ofFrac 1223 20020,
    NQ.ofNat 1, NQ.ofFrac 921 3080, NQ.ofFrac 371 550,
    some (NQ.ofFrac 921 7700)⟩

/-- Literal width witnesses for the five normalized targets. -/
def highFourthChoices : ℕ → List Choice
  | 8 => [⟨0, 0, 0⟩, ⟨7, 1, 0⟩, ⟨6, 1, 0⟩, ⟨2, 2, 0⟩, ⟨2, 2, 0⟩, ⟨3, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨3, 2, 0⟩, ⟨2, 2, 0⟩, ⟨2, 3, 0⟩, ⟨2, 5, 5⟩]
  | 9 => [⟨0, 0, 0⟩, ⟨0, 0, 9⟩, ⟨3, 3, 0⟩, ⟨3, 2, 0⟩, ⟨2, 2, 0⟩, ⟨4, 1, 0⟩, ⟨3, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 2, 0⟩, ⟨2, 2, 0⟩, ⟨2, 4, 4⟩]
  | 10 => [⟨0, 0, 0⟩, ⟨0, 0, 10⟩, ⟨2, 4, 5⟩, ⟨4, 2, 0⟩, ⟨2, 2, 0⟩, ⟨2, 2, 0⟩, ⟨4, 1, 0⟩, ⟨3, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 2, 0⟩, ⟨2, 3, 0⟩]
  | 11 => [⟨0, 0, 0⟩, ⟨0, 0, 11⟩, ⟨3, 4, 0⟩, ⟨2, 3, 0⟩, ⟨3, 2, 0⟩, ⟨2, 2, 0⟩, ⟨5, 1, 0⟩, ⟨4, 1, 0⟩, ⟨3, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 2, 0⟩]
  | 12 => [⟨0, 0, 0⟩, ⟨0, 0, 12⟩, ⟨0, 0, 6⟩, ⟨3, 3, 4⟩, ⟨4, 2, 0⟩, ⟨2, 2, 0⟩, ⟨2, 2, 0⟩, ⟨5, 1, 0⟩, ⟨4, 1, 0⟩, ⟨3, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩]
  | _ => []

private theorem fourthChoices_checked : ∀ b : Fin 13, 8 ≤ b.val →
    supportScoreOK (highFourthGate b.val) [0, 1] (highFourthChoices b.val) = true := by
  decide +kernel

/-- Every exceptional rank-two profile has total width at most `371/550`. -/
theorem highFourth_score {b : ℕ} (h₀ : 8 ≤ b) (h₁ : b < 13) {w : ℕ → ℝ}
    (hw : WidthRows (highFourthGate b) [0, 1] w) :
    ((List.range 13).map w).sum ≤ ((highFourthGate b).total.val : ℝ) :=
  supportScore_sound (fourthChoices_checked ⟨b, h₁⟩ h₀) hw

/-- The literal fourth-strip heights are arity times the enclosing sample. -/
theorem highFourth_height (b h : ℕ) :
    (height (highFourthGate b) h).val = (h : ℚ) * (921 / 7700) := by
  have hz : NQ.tsub (NQ.nsmul 2 (NQ.ofNat 1)) (NQ.ofNat 2) = NQ.ofNat 0 := by rfl
  have ht : ¬ NQ.le (NQ.ofNat 1) (NQ.nsmul (h / 2) (NQ.ofNat 0)) = true := by
    intro hip
    have hip' := (NQ.le_iff _ _).mp hip
    simp [NQ.val_ofNat, NQ.val_nsmul] at hip'
    exact (by decide : ¬ (1 : ℚ) ≤ 0) hip'
  unfold height
  change NQ.val (if NQ.le (NQ.ofNat 1) (NQ.nsmul (h / 2)
      (NQ.tsub (NQ.nsmul 2 (NQ.ofNat 1)) (NQ.ofNat 2))) = true then _ else _) = _
  rw [hz, ite_eq_right ht]
  simp [highFourthGate, NQ.val_nsmul, NQ.val_ofFrac]

end Erdos361.Certificates.A15Powers
