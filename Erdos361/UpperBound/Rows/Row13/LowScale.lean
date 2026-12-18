module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Certificates.Ranks.LargeRow13
import Erdos361.Certificates.Ranks.Row13
import Erdos361.UpperBound.Rows.Row13.ProfileTail
import Erdos361.UpperBound.Rows.T1.RankProfile
import Erdos361.UpperBound.Rows.Row13.Reverse
import Erdos361.UpperBound.Rows.Row13.SmallOrders
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The order-seven obstruction at small positive minimum scale -/

@[expose] public section

open Filter Topology
open scoped BigOperators Pointwise

namespace Erdos361

open Erdos361.Certificates.Ranks

/-- An excessive prefix at positive minimum scale at most `s/3` forces an order-seven
physical tail. The other odd quotient orders are ruled out by the rank costs. -/
theorem row13_lowScale_orderSeven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n)) (ha : 0 < a)
    (hs0 : 1 / 3 ≤ s) (hs1 : s ≤ 2 / 5) (has : 3 * a ≤ s) (hexcess : s / 4 < P s) :
    ∃ (b : ZMod 7) (C : Finset (ZMod 7)) (F : ℕ → ℝ) (ℓ : ℝ),
      0 ∈ C ∧ C.card = 3 ∧ b ∉ C + C ∧ (∀ᶠ n : ℕ in U, (n : ZMod 7) = b) ∧
      1 - s - a / 2 ≤ ℓ ∧ 17 * s / 12 ≤ ℓ ∧ ℓ < 1 ∧
      Tendsto (fun n => F n / n) U (𝓝 (1 - ℓ)) ∧
      ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod 7) ∈ C → F n ≤ z → z ∈ S n := by
  obtain ⟨u, v, hu, hv, hbudget, href, hcap, hℓ₁, hpair⟩ :=
    exists_row13_reversePair hP ha has hs1 hexcess
  let ℓ := 1 - (u + v) + 3 * a / 2
  change 17 * s / 12 ≤ ℓ at hcap
  obtain ⟨e, b, C, F, heOdd, hndvd, hC0, hC, hCmiss, hb, hF, htail⟩ :=
    row13_profile_pair_tail hP hS ha hu hv hbudget hpair
  have he0 : 0 < e := by obtain ⟨k, hk⟩ := heOdd; omega
  have : NeZero e := ⟨he0.ne'⟩
  have heR : (0 : ℝ) < e := by exact_mod_cast he0
  have hs : 0 < s := by linarith
  have heOdd' : e % 2 = 1 := by
    obtain ⟨k, hk⟩ := heOdd
    omega
  have hF' : Tendsto (fun n => F n / n) U (𝓝 (1 - ℓ)) := by
    rwa [show 1 - ℓ = u + v - 3 * a / 2 by dsimp only [ℓ]; ring]
  have hlabels (r : ZMod e) (hr : r ∈ C) : LabelTail U S e r (1 - ℓ) :=
    T1.labelTail_of_scaled_threshold hP.le_atTop hF'
      (htail.mono fun _ h z hz hcut => h z (hz ▸ hr) hcut)
  have he : e = 7 ∨ e = 9 ∨ 11 ≤ e := by
    by_cases h : 11 ≤ e
    · exact Or.inr (Or.inr h)
    · interval_cases e <;> simp_all
  rcases he with rfl | rfl | he
  · exact ⟨b, C, F, ℓ, hC0, by omega, hCmiss, hb, href, hcap, hℓ₁, hF', htail⟩
  all_goals
    obtain ⟨m, z, hm, hcount, hcost⟩ := T1.saturated_rank_profile_of_tail (D := 30) (c := s) (ℓ := ℓ)
      hP (hS.mono fun _ h => h.1) ha.le (by linarith) (by linarith) (by linarith) hℓ₁.le
      hb C hC0 hC hCmiss hlabels
  · have hm' : m ≤ 4 := by omega
    have h₁ (h : 1 ≤ m) : ℓ ≤ 5 * z 1 := by
      have hc := hcost.single 1 (by decide) h 5 (by decide) (fun d hd hd' => by
        have hd9 := row13_orderNine_divisor hd hd'
        subst d
        decide +kernel)
      simpa using hc
    have h₂ (h : 2 ≤ m) : ℓ ≤ 3 * z 2 := by
      have hc := hcost.single 2 (by decide) h 3 (by decide) (fun d hd hd' => by
        have hd9 := row13_orderNine_divisor hd hd'
        subst d
        decide +kernel)
      simpa using hc
    have h₁₄ (h : 4 ≤ m) : ℓ ≤ z 1 + z 4 := by
      refine hcost.pair 1 4 (by decide) (by omega) (by decide) h fun d hd hd' => ?_
      have hd9 := row13_orderNine_divisor hd hd'
      subst d
      decide +kernel
    have h₂₃ (h : 3 ≤ m) : ℓ ≤ z 2 + z 3 := by
      refine hcost.pair 2 3 (by decide) (by omega) (by decide) h fun d hd hd' => ?_
      have hd9 := row13_orderNine_divisor hd hd'
      subst d
      decide +kernel
    exact ((not_le.mpr hexcess)
      (row13_orderNine_bound z hs0 hs1 ha.le href hm' hcount h₁ h₂ h₁₄ h₂₃)).elim
  · have hbound : ((m : ℝ) + 1) * s - ∑ j ∈ Finset.Icc 1 m, z j ≤ (e : ℝ) * s / 4 := by
      by_cases h : e ≤ 69
      · have hb := row13_finite_bound he h heOdd' hndvd hm hs.le hcap hcost
        nlinarith [mul_nonneg (mul_nonneg heR.le hs.le) (by norm_num : (0 : ℝ) ≤ 1 / 4 - 95 / 396)]
      · have hb := row13_large_bound (by omega) heOdd' hm hs.le hcap hcost
        nlinarith [mul_nonneg (mul_nonneg heR.le hs.le) (by norm_num : (0 : ℝ) ≤ 1 / 4 - 98341 / 393624)]
    nlinarith [mul_lt_mul_of_pos_left hexcess heR]

end Erdos361
