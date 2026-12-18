module

public import Erdos361.Exact.TenRiseData
import Erdos361.Exact.TenRiseEquality
import Erdos361.Exact.TenRiseLarge
import Erdos361.Exact.TenRiseLev
import Erdos361.Exact.TenRiseSmall
import Erdos361.UpperBound.Rows.Row2.Assembly
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The full first band on the rising order-ten interval -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

theorem ten_rise_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 921 / 3080 < s) (hu : s < 3 / 10) (hm : s - 27 / 110 ≤ P s) :
    P s = s - 27 / 110 ∧ P (1 / 10) - P (1 / 11) = 1 / 110 := by
  have hrow := Row2.holds (921 / 3080) (by norm_num) (by norm_num)
  have hbound := Shared.profileLeOfThreshold (U : Filter ℕ) S P 4620 (921 / 3080) _
    hP.toIsProfile (by norm_num) ((hS.mono fun _ hn => hn.1).and hP.omits) hrow
  norm_num at hbound
  have hsite := Shared.profile_sub_le hP.toIsProfile hl.le
  have hmc : P (921 / 3080) = 3 / 56 := by linarith
  have htail : P s - P (921 / 3080) = s - 921 / 3080 := by linarith
  have h420 : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n) :=
    hS.mono fun _ hn => ⟨(by decide : 420 ∣ 4620).trans hn.1, hn.2⟩
  have ha := ten_rise_positive hP h420 hl hu htail
  have hproj := ten_rise_projection hP h420 hl hu htail ha
  have hmin := ten_rise_small hP h420 ha hmc hproj
  have hmax := ten_rise_large hP h420 hmc hproj
  have hc := ten_rise_clusters hP h420 hl hu htail hmc hproj hmin hmax
  exact ⟨by linarith, ten_rise_equality hP hmc hc⟩

end Erdos361.Reciprocal
