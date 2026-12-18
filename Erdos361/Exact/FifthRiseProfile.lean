module

public import Erdos361.Exact.FifthRiseData
import Erdos361.Exact.FifthRiseInterior
import all Erdos361.Exact.FifthRiseLarge
import Erdos361.Exact.FifthRiseMid
import Erdos361.Exact.FifthRiseOne
import Erdos361.Exact.FifthRiseSmall
import Erdos361.Exact.FifthRiseThree
import Erdos361.Exact.FifthRiseTiny
import Erdos361.Exact.FifthRiseTwo
import Erdos361.Exact.FifthsLarge

/-!
# Equality on the rise to two fifths

A full terminal interval forces the large-minimum branch. The profile
then reaches equality at two fifths and fills the first band.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a r s : ℝ}

/-- Interior saturation alone suffices, independently of the anchor
from which the terminal interval was obtained. -/
theorem fifth_rise_shape (D : FifthRiseData U S P a r s) :
    P (1 / 5) - P (1 / 6) = 1 / 30 := by
  rcases le_or_gt r (3 * a) with ha | ha
  · have hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n) :=
      D.hS.mono fun _ hn => ⟨(by decide : 30 ∣ 420).trans hn.1, hn.2⟩
    exact fifths_large D.hP hS (fifth_rise_windows D ha).2.1.le (fifth_rise_large D ha)
  exfalso
  rcases lt_or_ge r (4 * a) with hb | hb
  · obtain ⟨ha', hp, hq, ht, j, b, hj, L⟩ := fifth_rise_three D ha.le hb
    rcases L.hj.eq_or_lt with rfl | hj'
    · exact fifth_rise_one D L ha' ha.le hp hq ht
    · exact fifth_rise_two D L ha' hp hq ht hj' hj
  rcases lt_or_ge r (6 * a) with hc | hc
  · exact fifth_rise_mid D hb hc
  rcases le_or_gt a (3 / 100) with hd | hd
  · exact fifth_rise_tiny D hd
  · exact fifth_rise_small D hd hc

/-- At either anchor a competitive prefix saturates the site bound
and has full mass on the first band. -/
theorem fifth_rise_profile (hl : 23 / 60 < s) (hu : s < 2 / 5)
    (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, FifthRiseRange s n ∧ 0 < leastPositive (S n))
    (hm : s - 3 / 10 ≤ P s) :
    P s = s - 3 / 10 ∧ P (1 / 5) - P (1 / 6) = 1 / 30 := by
  obtain ⟨r, D⟩ := fifth_rise_data hl hu hP hS hm
  exact ⟨D.hfull, fifth_rise_shape D⟩

end Erdos361.Reciprocal
