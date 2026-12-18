module

public import Erdos361.UpperBound.Anchors.A15.DoubledOrdinary
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Two mixed rank words for the composite doubled quotients -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.A15

open Shared T6

private theorem divisor_twentyfive {d : ℕ} (hd₁ : 1 < d) (hd : d ∣ 25) (hd420 : ¬ d ∣ 420) : d = 25 := by
  have hdle := Nat.le_of_dvd (by decide : 0 < 25) hd
  interval_cases d <;> norm_num [Nat.dvd_iff_mod_eq_zero] at *

private theorem divisors_twentyseven {d : ℕ} (hd₁ : 1 < d) (hd : d ∣ 27) (hd420 : ¬ d ∣ 420) :
    d = 9 ∨ d = 27 := by
  have hdle := Nat.le_of_dvd (by decide : 0 < 27) hd
  interval_cases d <;> norm_num [Nat.dvd_iff_mod_eq_zero] at *

private theorem census_twentyfive_except_six {m : ℕ} (hm : m ≤ 12) (hbad : m ≠ 6) :
    checkDoubledCardinality 25 m = true := by
  interval_cases m <;> first | contradiction | decide +kernel

private theorem census_twentyseven_except_seven {m : ℕ} (hm : m ≤ 13) (hbad : m ≠ 7) :
    checkDoubledCardinality 27 m = true := by
  interval_cases m <;> first | contradiction | decide +kernel

/-- Order 25 uses the ordinary widths except at six occupied nonzero labels,
where the mixed word with ranks `1,6,6` pays the deficit. -/
theorem doubled_twentyfive_rank_width_cap : DoubledMixedRankWidthCap 25 := by
  intro hodd m first hm hmin hword
  by_cases hbad : m = 6
  · subst m
    have hrep (j k : ℕ) (hj : j ∈ Finset.Icc 1 6) (hk : 0 < k)
        (hrank : contractedRank 25 25 ≤ k * (j * 25 / 25)) : (527 / 1000 : ℝ) / k ≤ first j := by
      apply hword.repeated hj hk
      intro d hd hdv hd420
      obtain rfl := divisor_twentyfive hd hdv hd420
      exact hrank
    have h1 := hrep 1 13 (by decide) (by decide) (by decide)
    have h2 := hrep 2 7 (by decide) (by decide) (by decide)
    have h3 := hrep 3 5 (by decide) (by decide) (by decide)
    have h4 := hrep 4 4 (by decide) (by decide) (by decide)
    have h5 := hrep 5 3 (by decide) (by decide) (by decide)
    have hmix := hword (![1, 6, 6]) (fun i => by fin_cases i <;> decide)
      (fun d hd hdv hd420 => by obtain rfl := divisor_twentyfive hd hdv hd420; decide)
    rw [show Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) by decide]
    norm_num [Fin.sum_univ_three, Finset.sum_insert] at h1 h2 h3 h4 h5 hmix ⊢
    linarith only [h1, h2, h3, h4, h5, hmix]
  · exact doubled_rank_width_cap_at_cardinality hodd hm hmin (fun _ hj _ hk => hword.paired hodd hj hk)
      (fun _ hj _ hh => hword.repeated hj hh) (census_twentyfive_except_six hm hbad)

/-- Order 27 uses the ordinary widths except at seven occupied nonzero
labels, where the mixed word with ranks `2,6,6` pays the deficit. -/
theorem doubled_twentyseven_rank_width_cap : DoubledMixedRankWidthCap 27 := by
  intro hodd m first hm hmin hword
  by_cases hbad : m = 7
  · subst m
    have hrep (j k : ℕ) (hj : j ∈ Finset.Icc 1 7) (hk : 0 < k)
        (h₉ : contractedRank 27 9 ≤ k * (j * 9 / 27))
        (h₂₇ : contractedRank 27 27 ≤ k * (j * 27 / 27)) : (527 / 1000 : ℝ) / k ≤ first j := by
      apply hword.repeated hj hk
      intro d hd₁ hdv hd420
      rcases divisors_twentyseven hd₁ hdv hd420 with rfl | rfl
      · exact h₉
      · exact h₂₇
    have h1 := hmin 1 (by decide)
    have h2 := hmin 2 (by decide)
    have h3 := hrep 3 5 (by decide) (by decide) (by decide) (by decide)
    have h4 := hrep 4 4 (by decide) (by decide) (by decide) (by decide)
    have h5 := hrep 5 3 (by decide) (by decide) (by decide) (by decide)
    have h7 := hrep 7 2 (by decide) (by decide) (by decide) (by decide)
    have hmix := hword (![2, 6, 6]) (fun i => by fin_cases i <;> decide)
      (fun d hd hdv hd420 => by rcases divisors_twentyseven hd hdv hd420 with rfl | rfl <;> decide)
    rw [show Finset.Icc 1 7 = ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) by decide]
    norm_num [Fin.sum_univ_three, Finset.sum_insert] at h1 h2 h3 h4 h5 h7 hmix ⊢
    linarith only [h1, h2, h3, h4, h5, h7, hmix]
  · exact doubled_rank_width_cap_at_cardinality hodd hm hmin (fun _ hj _ hk => hword.paired hodd hj hk)
      (fun _ hj _ hh => hword.repeated hj hh) (census_twentyseven_except_seven hm hbad)

/-- Every actual contracted doubled tail at order 25 or 27 satisfies the
anchor prefix cap. The conservative divisor checks cover all possible targets. -/
theorem profile_le_of_composite_doubled_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {e : ℕ} (he : e = 25 ∨ e = 27)
    (hP : StandingProfile U S P a) (ha : 27 / 1000 ≤ a)
    (T : Finset (ZMod e)) (b : ZMod e) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e)
    (hc : ContractedTailRanks T b) (htail : ∀ r ∈ T, ProfileTail U S (1 : ZMod e) r (1 / 2 - a))
    (hclass : ∀ᶠ n : ℕ in U, 420 ∣ n) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) :
    P (921 / 3080) ≤ 3 / 56 := by
  by_cases ha' : a ≤ (921 / 3080 : ℝ)
  · have he₀ : 0 < e := by rcases he with rfl | rfl <;> decide
    have : NeZero e := ⟨he₀.ne'⟩
    have h1 : IsUnit ((1 : ℕ) : ZMod e) := by simp
    obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP (by norm_num : (0 : ℝ) ≤ 921 / 3080) he₀ h1
    have hcap : DoubledMixedRankWidthCap e := by
      rcases he with rfl | rfl
      · exact doubled_twentyfive_rank_width_cap
      · exact doubled_twentyseven_rank_width_cap
    exact profile_le_of_doubled_mixed_rank_width_cap (H := 1 / 2 - a) D hP hcap hE ha ha'
      (by linarith only [ha']) (by linarith only [ha]) T b hT₀ hT hc htail hclass hb
  · rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (le_of_not_ge ha')]
    norm_num

end Erdos361.A15
