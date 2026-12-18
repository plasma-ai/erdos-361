module

public import Erdos361.Exact.FinalDonor14Rows
import Erdos361.UpperBound.Rows.Row6.O2HeavyDonor
import Erdos361.UpperBound.Rows.Row6.O2TripleFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Reduction of the parameter-four case to the seven middle cells -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal.FinalDonor14

open Row6 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

set_option maxHeartbeats 1000000 in
theorem reduction (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 2 / 21 ≤ a) (ha₂ : a < 5 / 48)
    (D : O2Donor U S P a) (hd : D.d = 1)
    (hk : D.k = 4 ∨ D.k = 3 ∧ D.b - a = 4 * P (37 / 84 - 3 * a) ∧ a = 2 / 21)
    (hp : 3 / 28 - a ≤ P (37 / 84 - 3 * a)) (hcap : WindowPairCap P a)
    (hm : 3 / 28 ≤ P (37 / 84))
    (htie : a = 2 / 21 → D.b - a < 5 * P (37 / 84 - 3 * a))
    (cells : ∀ {p w : ℝ}, O2MiddleRows P a p w → O2MiddleGates a p w →
      2 / 21 ≤ a → a ≤ 8 / 81 → P (37 / 84) < 3 / 28) : False := by
  have ha : 0 < a := by linarith
  have hp₀ : 0 < P (37 / 84 - 3 * a) := by linarith
  have hspan : 4 * P (37 / 84 - 3 * a) ≤ D.b - a := by
    rcases hk with hk | ⟨-, hw, -⟩
    · simpa [hd, hk] using D.span
    · exact hw.ge
  have hb : a < D.b := by linarith
  have hKR := o2_kr5_donor_bound hP hclass (by linarith) (by linarith) hb D.b_le
    (D.actualPeriod ha) D.mass_eq.symm (D.smallStep hP (by rw [hd]; norm_num)) hcap
  rw [max_eq_left (by linarith only [hp, hspan, ha₂])] at hKR
  have hwidth : D.b - a ≤ 19 / 28 - 13 * a / 2 := by linarith only [hm, hKR]
  have hw : D.b - a < 5 * P (37 / 84 - 3 * a) := by
    rcases ha₁.eq_or_lt with heq | hlt
    · exact htie heq.symm
    · linarith only [hwidth, hp, hlt]
  have hd' : D.toPrefixDonor.d = 1 := hd
  have hno {h : ℕ} (hh : 8 ≤ h) := D.toPrefixDonor.no_straddle_of_dvd hP (h := h)
    (by rcases hk with hk | ⟨hk, -⟩ <;> rw [show D.toPrefixDonor.k = _ from hk] <;> omega)
    (by rw [hd']; norm_num) (Filter.Eventually.of_forall fun n => by rw [hd']; exact one_dvd n)
  have h₉ : 1 ≤ 9 * a + 8 * (D.b - a) - 20 * P (37 / 84 - 3 * a) := by
    have h := hno (h := 9) (by decide)
    by_contra! hlt
    apply h
    rcases hk with hk | ⟨hk, heq, -⟩ <;>
      norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd',
        show D.toPrefixDonor.k = _ from hk] <;> constructor <;> linarith
  have hmax : a ≤ 16 / 161 := by linarith only [hp, h₉, hwidth]
  rcases le_or_gt a (8 / 81) with hlo | hhi
  swap
  · rcases hk with hk | ⟨-, -, heq⟩
    · exact upper hP hclass hhi hmax D hd hk hp hcap h₉ hwidth hm
    · linarith only [heq, hhi]
  have h₈ : 8 * a + 20 * P (37 / 84 - 3 * a) ≤ 1 := by
    have h := hno (h := 8) (by decide)
    by_contra! hgt
    apply h
    rcases hk with hk | ⟨hk, heq, -⟩ <;>
      norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd',
        show D.toPrefixDonor.k = _ from hk] <;> constructor <;> linarith
  have gates : O2MiddleGates a (P (37 / 84 - 3 * a)) (D.b - a) :=
    ⟨hp, hspan, hw.le, by linarith only [D.b_le], h₈, h₉, hwidth⟩
  have hfloor : P (37 / 84) ≤ P (37 / 84 - 3 * a) + a := by
    rcases le_or_gt (P (37 / 84)) (3 / 28) with h | h
    · linarith
    · exact o2_profile_le_donor_add_scale_of_excess hP hclass ha₁ (by linarith) h
  have hrows := rows hP hclass (by linarith) D hd
    (hk.imp_right fun h => ⟨h.1, h.2.1⟩) hp₀ hw hcap hfloor
  exact hm.not_gt (cells hrows gates ha₁ hlo)

end Erdos361.Reciprocal.FinalDonor14
