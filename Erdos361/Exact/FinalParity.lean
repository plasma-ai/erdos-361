module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.Exact.FinalMidPhaseO1
import Erdos361.Exact.FinalParityLow
import Erdos361.Exact.FinalParityOther
import Mathlib.Tactic.Linarith

/-! # Exclusion of equality on the full O1 range -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row6

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

theorem final_parity (hP : StandingProfile U S P a) (hd : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha : 783 / 10000 ≤ a) (ha' : a ≤ 4 / 49) (hm : P (37 / 84) = 3 / 28) : False := by
  have h4 := final_o1_nosat hP hd hm ha ha'
  by_cases hsmall : P (37 / 84 - 4 * a) ≤
      if a ≤ 79 / 1000 then 1 / 250 else if a ≤ 2 / 25 then 7 / 2000
      else if a ≤ 81 / 1000 then 3 / 1000 else 1 / 500
  · exact profile_le_o1_small_eq hP hd hm h4 ha ha' hsmall
  have hp : 0 < P (37 / 84 - 4 * a) := by
    have h := lt_of_not_ge hsmall
    split_ifs at h <;> linarith
  obtain ⟨D⟩ := exists_o1Donor hP (by linarith) hp
  rcases le_or_gt 8 D.d with h | h
  · exact profile_le_o1_wide_eq hP hd hm h4 ha ha' D h
  rcases le_or_gt 8 (D.d * D.k) with hdk | hdk
  · exact profile_le_o1_eight_eq hP hd hm h4 ha ha' (D.smallStep h) (D.massCap hdk)
  exact o1_low_eq hP hd hm ha ha' D hdk hsmall


end Erdos361.Reciprocal
