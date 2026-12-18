module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith

/-! # Consequences for the donor

The Lipschitz bound transfers the excess `P(11/26) > 37/364` to the join `59/140`. The pure
triple bounds the donor mass from below. `CertificateC` verifies the affine inequalities for the
step-two donor. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Shared

/-- **Transfer to the join.** -/
theorem joinTransfer : JoinTransfer := by
  intro l _ S P ε hP hs
  have hsub := profile_sub_le hP (show (59 / 140 : ℝ) ≤ 11 / 26 by norm_num)
  linarith

/-- **Donor entry.** Apply the pure triple bound at `t` with period twice the least positive
member, then use the site bound between `t` and `11/26`. -/
theorem donorEntry : DonorEntry := by
  intro U S P a hP h420 hH ha ha'
  have hy : IsActualPeriod U S (fun n => 2 * leastPositive (S n)) (2 * a) := by
    refine ⟨Eventually.of_forall ?_, ?_, by linarith⟩
    · intro n
      classical
      have hx : leastPositive (S n) ∈ S n := by
        by_cases h : {x : ℕ | 0 < x ∧ x ∈ S n}.Nonempty
        · exact (Nat.sInf_mem h).2
        · rw [Set.not_nonempty_iff_eq_empty] at h
          simp [leastPositive, h]
      simpa only [two_mul] using (S n).add_mem hx hx
    · simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using
        (tendsto_const_nhds (x := (2 : ℝ))).mul hP.scale
  have htriple := pureTriple U S P a _ (2 * a) ((1 + 2 * a) / 3) hP h420 hy
    (by linarith) (by linarith) (by linarith)
  have hql : (1 + 2 * a) / 3 - 2 * a = (1 - 4 * a) / 3 := by ring
  rw [windowMass, hql] at htriple
  have hsite := profile_sub_le hP.toIsProfile (show (1 + 2 * a) / 3 ≤ 11 / 26 by linarith)
  exact ⟨htriple, by linarith, by linarith⟩

/-- **Join form.** The site bound makes the vacancy at the join nonnegative and at most the
vacancy at `11/26`. -/
theorem donorEntryJoin : DonorEntryJoin := by
  intro U S P a hP h420 hH ha ha'
  obtain ⟨-, -, hp⟩ := donorEntry U S P a hP h420 hH ha (by linarith)
  have hjoin := profile_sub_le hP.toIsProfile (show (1 + 2 * a) / 3 ≤ 59 / 140 by linarith)
  have hs := profile_sub_le hP.toIsProfile (show (59 / 140 : ℝ) ≤ 11 / 26 by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- **Affine bounds for the step-two donor.** Every gate is affine in `a`, so its sign on an
interval follows from the bounds on `a`. -/
theorem certificateC : CertificateC := by
  unfold CertificateC
  dsimp only
  refine ⟨fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a _ _ => ?_⟩
  · constructorm* _ ∧ _ <;> linarith
  · constructorm* _ ∧ _ <;> linarith
  · constructorm* _ ∧ _ <;> linarith
  · by_cases h : a ≤ 153 / 1274
    · exact Or.inl h
    · by_cases h' : a ≤ 9 / 70
      · exact Or.inr (Or.inl ⟨by linarith, h'⟩)
      · exact Or.inr (Or.inr (by linarith))

end Erdos361.Shared
