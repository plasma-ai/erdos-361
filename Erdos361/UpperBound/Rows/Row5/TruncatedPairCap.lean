module

public import Erdos361.UpperBound.Rows.Row5.PairCap
import Erdos361.Certificates.Row5PairCaps.Data
import Erdos361.UpperBound.General.DenseZeroClass
import Erdos361.UpperBound.General.OrderNineReceiver
import Erdos361.UpperBound.General.SaturatedPrimeReceiver
import Erdos361.UpperBound.General.ThreeWindows
import Erdos361.UpperBound.Rows.Row5.PairCapBounded
import Erdos361.UpperBound.Rows.Row5.PairCapLarge
import Erdos361.UpperBound.Rows.Row5.Small
import Erdos361.UpperBound.Shared.Lev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Truncated pair caps for the small-scale Row 5 cells -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Pointwise BigOperators

namespace Erdos361.Row5

open Shared

open Certificates Certificates.Cert6C Certificates.Row5PairCaps in
private theorem smallPrimeCeiling {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {b : ZMod 13} {A B : Finset (ZMod 13)} {X Z : ℕ → ℕ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 21 / 5000 ≤ a) (has : a ≤ 59 / 140) (hex : 1 / 10 < P (59 / 140))
    (hb₀ : b ≠ 0) (hA : 0 ∈ A) (hAB : A ⊆ B)
    (hmiss : b ∉ (A + B) + (A + B)) (hcard : 2 * (A + B).card + 1 = 13)
    (hsat : ∀ᶠ n : ℕ in U, (n : ZMod 13) = b ∧
      SaturatedWindowPair (S n) n (leastPositive (S n)) (X n) (Z n) 13 A B)
    (htail : ∀ c ∈ A + B, LabelTail U S 13 c (23 / 50)) :
    P (59 / 140) ≤ 1 / 10 := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hs : (prefixCutoff.val : ℝ) = 59 / 140 := by norm_num [prefixCutoff, NQ.val, NQ.den]
  have hf : (smallFloor.val : ℝ) = 21 / 5000 := by norm_num [smallFloor, NQ.val, NQ.den]
  have hC : (smallTail.val : ℝ) = 23 / 50 := by norm_num [smallTail, NQ.val, NQ.den]
  have hzc : (smallZero.val : ℝ) = 53 / 140 := by norm_num [smallZero, NQ.val, NQ.den]
  have hdvd : ∀ᶠ n in U, 13 ∣ leastPositive (S n) := hsat.mono fun _ hn => hn.2.orderDvd
  have hzero : (0 : ZMod 13) ∈ A + B := by
    simpa only [add_zero] using Finset.add_mem_add hA (hAB hA)
  have hNoTail := (conductors_excluded hP h420 hex).2.2
  obtain ⟨T, Q, m, hT, hQ, hrows, hsum⟩ := exists_primeReceiverRows
    (s := prefixCutoff.val) (lo := smallFloor.val) (C := smallTail.val)
    (zeroBound := smallZero.val) hP (by rw [hs]; norm_num) (by rw [hs]; norm_num) (by rwa [hf])
    (by rwa [hs]) (by rw [hC]; norm_num) (by rw [hs, hC]; norm_num) hb₀
    (hsat.mono fun _ hn => hn.1) hzero hcard hmiss (fun c hc => by rw [hC]; exact htail c hc) (by
      intro μ lam hL
      have h := denseZeroClass_labelMass_le hP (by decide) (by rw [hs]; norm_num) (by rwa [hs])
        hdvd hL hNoTail
      exact h.trans (max_le (by rw [hs, hzc]; norm_num) (by rw [hs, hzc]; linarith only [ha])))
  have hbound := Row5PairCaps.bound_of_tableAt (e := 13) (by decide) (by decide) smallTable13_ok hT hQ hrows
  have hQ₀ : 0 ∉ Q := fun h => (Finset.mem_filter.mp (hQ h)).2.1 rfl
  rw [Finset.sum_insert hQ₀, hsum, hs] at hbound
  have hpos : (0 : ℝ) < (13 : ℕ) := by norm_num
  exact (le_of_mul_le_mul_left hbound hpos).trans (by norm_num [targetBound, NQ.val, NQ.den])

/-- The truncated half-period caps used by the small-scale cells. -/
theorem truncatedPairCap4620 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a lo C u v : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n) (ha : lo ≤ a) (ha₁ : a ≤ 1 / 24)
    (hcell : (lo = 21 / 5000 ∧ C = 9 / 20) ∨ (lo = 1 / 100 ∧ C = 23 / 50))
    (hex : 1 / 10 < P (59 / 140)) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (htotal : u + v ≤ C + 3 * a / 2) (hbudget : 2 * (u + v) ≤ 1 + a) :
    windowMass P a u + windowMass P a v ≤ a / 2 := by
  have hfloor : 21 / 5000 ≤ a := by
    rcases hcell with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> linarith only [ha]
  have hC : 0 ≤ C := by rcases hcell with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  have hCmax : C ≤ 23 / 50 := by rcases hcell with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  have hbase : lo ≤ (1 - C) / 2 := by
    rcases hcell with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hcutoff : (1 - C) / 2 ≤ 59 / 140 := by
    rcases hcell with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  have ha₀ : 0 < a := by linarith only [hfloor]
  have has : a ≤ 59 / 140 := by linarith only [ha₁]
  have hy := leastPositive_actualPeriod hP ha₀
  have hEven := hclass.mono fun _ hn => even_iff_two_dvd.mpr ((by decide : 2 ∣ 4620).trans hn)
  have h420 := hclass.mono fun _ hn => (by decide : 420 ∣ 4620).trans hn
  have h₃ := hclass.mono fun _ hn => (by decide : 3 ∣ 4620).trans hn
  let H := min C (1 / 2 - a)
  have hHC : H ≤ C := min_le_left _ _
  have hH : H + 3 * a / 2 ≤ (1 + a) / 2 := by
    have h : H ≤ 1 / 2 - a := min_le_right _ _
    linarith only [h]
  have hsorted (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (htotal : u + v ≤ C + 3 * a / 2)
      (hbudget : 2 * (u + v) ≤ 1 + a) : windowMass P a u + windowMass P a v ≤ a / 2 := by
    have htotal' : u + v ≤ H + 3 * a / 2 := by
      have h : u + v - 3 * a / 2 ≤ H :=
        le_min (by linarith only [htotal]) (by linarith only [hbudget])
      linarith only [h]
    apply truncatedPairCap_of_saturatedWindowCeilings hP hEven hy hH hex _ hu huv htotal'
    intro x z e b A B X Z hx _ htot he ho hb₀ hA hAB hmiss hcard hX hZ hsat htail
    have hb := hsat.mono fun _ hn => hn.1
    have hbudget' : 2 * (x + z) ≤ 1 + a := by linarith only [htot, hH]
    have hdiv := not_dvd_of_label hb₀ hb hclass
    have hT₀ : (0 : ZMod e) ∈ A + B := by
      simpa only [add_zero] using Finset.add_mem_add hA (hAB hA)
    have htail' {C' : ℝ} (hHC' : H ≤ C') (c : ZMod e) (hc : c ∈ A + B) :
        LabelTail U S e c C' := by
      intro ε hε
      filter_upwards [htail c hc ε hε] with n hn w hw hcut
      apply hn w hw
      exact (mul_le_mul_of_nonneg_right (add_le_add hHC' (le_refl ε)) (Nat.cast_nonneg n)).trans hcut
    have hcases : e = 9 ∨ e = 13 ∨ 17 ≤ e := by
      by_cases h : 17 ≤ e
      · exact Or.inr (Or.inr h)
      · have hlt := Nat.lt_of_not_ge h
        interval_cases e <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
          exact (hdiv (by decide)).elim | norm_num [Nat.odd_iff] at ho
    rcases hcases with rfl | rfl | he₁₇
    · have hz : z < 1 := by linarith only [htot, hH, hx, ha₀, ha₁]
      have h := profile_le_of_orderNineSaturatedPair Shared.sumsetGrowth hP hy hX hZ hz h₃ hb hb₀
        hA hAB hcard hmiss (hsat.mono fun _ hn => hn.2) hbudget'
        (by linarith only [hHC, hCmax]) htail
      exact (profile_monotone hP.toIsProfile (by norm_num : (59 / 140 : ℝ) ≤ 11 / 26)).trans
        (h.trans (by norm_num))
    · exact smallPrimeCeiling hP h420 hfloor has hex hb₀ hA hAB hmiss hcard hsat
        (htail' (hHC.trans hCmax))
    · by_cases he₁₉₉ : e ≤ 199
      · obtain ⟨Q, arity, hQ, hre, hpair, hnum⟩ := pairCapBoundedSmall he₁₇ he₁₉₉ ho hdiv
        exact profile_le_of_halfSupport_boundedRankCaps hP (by norm_num) (by norm_num) hfloor
          (by norm_num) (by norm_num) (by norm_num) hb hclass (A + B) hT₀ hcard
          (htail' (hHC.trans hCmax)) arity hQ hre hpair hnum
      · have he₂₀₁ : 201 ≤ e := by obtain ⟨k, hk⟩ := ho; omega
        exact profile_le_of_halfSupport_largeRankCap_of_dvd (D := 4620) (E₀ := 201) (M := 399) (K := 8)
          hP (by norm_num) (by norm_num) ha hbase hcutoff hC (by linarith only [hCmax])
          (by decide) he₂₀₁ (by decide) ho hb hclass (by decide) (A + B) hT₀ hcard (htail' hHC)
          fun _ hz => pairCapLargeSmallEnvelope hcell hz
  rcases le_total u v with h | h
  · exact hsorted u v hu h htotal hbudget
  · rw [add_comm]
    exact hsorted v u hv h (by linarith only [htotal]) (by linarith only [hbudget])

end Erdos361.Row5
