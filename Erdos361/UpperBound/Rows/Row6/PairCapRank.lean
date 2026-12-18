module

public import Erdos361.Certificates.Row6PairCap.Classes
public import Erdos361.UpperBound.General.OriginalRankReceiver
import Erdos361.Certificates.Row6PairCap.RankCover
import Erdos361.Certificates.Row6PairCap.SmallCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 6 pair cap: orders from seventeen

A saturated pair of odd order `e ≥ 17` missing the target, with a half support of tails from
height `149/320`, bounds `P(37/84)` by `3/28` at least scale `1/25`. The bounded orders
`e ≤ 199` use the rank receiver with its checked indices, and the larger orders use the
integral envelope with its checked rectangles. With tails from
`37/84` the tables of the class `(0, 37/84)` give the same bound at any scale, and with tails from
the height `C` of a small-scale class `(l, C)` its tables give it at `a ≥ l`. -/

@[expose] public section

open Filter

namespace Erdos361.Row6

open Certificates.Row6PairCap (Index IndexValid boundedIndexK0 boundedIndexK25
  boundedIndex_of_mem largeEnvelopeK0 largeEnvelopeK25 largeEnvelope_of_mem smallClass_bounds
  smallClasses)

/-- **Row 6 pair cap, orders from seventeen.** On multiples of `4620` with least scale at
least `1/25`, an odd order `e ≥ 17` missing the target with a half support of tails from
`149/320` gives `P(37/84) ≤ 3/28`. -/
theorem profile_le_of_rankSupport {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha : 1 / 25 ≤ a) {e : ℕ} {b : ZMod e} {T : Finset (ZMod e)} (he : 17 ≤ e)
    (heOdd : Odd e) (hb0 : b ≠ 0) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hT₀ : 0 ∈ T)
    (hT : 2 * T.card + 1 = e) (htail : ∀ c ∈ T, LabelTail U S e c (149 / 320)) :
    P (37 / 84) ≤ 3 / 28 := by
  have hmiss : ¬ e ∣ 4620 := by
    intro hdiv
    obtain ⟨n, hn, hnc⟩ := (hb.and hclass).exists
    exact hb0 (hn ▸ (ZMod.natCast_eq_zero_iff n e).mpr (hdiv.trans hnc))
  by_cases h199 : e ≤ 199
  · obtain ⟨i, rfl, hvalid⟩ := boundedIndexK25 he h199 heOdd hmiss
    apply profile_le_of_halfSupport_boundedRankCaps hP (by norm_num) (by norm_num) ha
      (by norm_num) (by norm_num) (by norm_num) hb hclass T hT₀ hT htail i.arity
      hvalid.pairLower hvalid.repeatOK hvalid.pairOK
    intro ν hν
    unfold boundedRankReceiverEnvelope
    apply (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < i.e))).mpr
    simpa only [mul_comm] using hvalid.ceiling ν hν
  · have he201 : 201 ≤ e := by obtain ⟨k, hk⟩ := heOdd; omega
    exact profile_le_of_halfSupport_largeRankCap hP (by norm_num) (by norm_num) ha
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) he201 (by norm_num)
      heOdd hb (hclass.mono fun _ h => (by norm_num : 105 ∣ 4620).trans h) T hT₀ hT htail
      fun z hz => largeEnvelopeK25 hz.1 hz.2

/-- **Row 6 pair cap, orders from seventeen, at any scale.** On multiples of `4620`, an odd order
`e ≥ 17` missing the target with a half support of tails from `37/84` gives
`P(37/84) ≤ 3/28`. -/
theorem profile_le_of_rankSupportK0 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha : 0 ≤ a) {e : ℕ} {b : ZMod e} {T : Finset (ZMod e)} (he : 17 ≤ e)
    (heOdd : Odd e) (hb0 : b ≠ 0) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hT₀ : 0 ∈ T)
    (hT : 2 * T.card + 1 = e) (htail : ∀ c ∈ T, LabelTail U S e c (37 / 84)) :
    P (37 / 84) ≤ 3 / 28 := by
  have hmiss : ¬ e ∣ 4620 := by
    intro hdiv
    obtain ⟨n, hn, hnc⟩ := (hb.and hclass).exists
    exact hb0 (hn ▸ (ZMod.natCast_eq_zero_iff n e).mpr (hdiv.trans hnc))
  by_cases h199 : e ≤ 199
  · obtain ⟨i, rfl, hvalid⟩ := boundedIndexK0 he h199 heOdd hmiss
    apply profile_le_of_halfSupport_boundedRankCaps hP (by norm_num) (by norm_num) ha
      (by norm_num) (by norm_num) (by norm_num) hb hclass T hT₀ hT htail i.arity
      hvalid.pairLower hvalid.repeatOK hvalid.pairOK
    intro ν hν
    unfold boundedRankReceiverEnvelope
    apply (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < i.e))).mpr
    simpa only [mul_comm] using hvalid.ceiling ν hν
  · have he201 : 201 ≤ e := by obtain ⟨k, hk⟩ := heOdd; omega
    exact profile_le_of_halfSupport_largeRankCap hP (by norm_num) (by norm_num) ha
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) he201 (by norm_num)
      heOdd hb (hclass.mono fun _ h => (by norm_num : 105 ∣ 4620).trans h) T hT₀ hT htail
      fun z hz => largeEnvelopeK0 hz.1 hz.2

/-- **Row 6 pair cap, orders from seventeen, at a small-scale class.** On multiples of `4620`,
an odd order `e ≥ 17` missing the target with a half support of tails from the height `C` of a
small-scale class `(l, C)` gives `P(37/84) ≤ 3/28` for `a ≥ l`. -/
theorem profile_le_of_rankSupportSmall {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {l C : Certificates.NQ} (hlC : (l, C) ∈ smallClasses)
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha : (l.val : ℝ) ≤ a)
    {e : ℕ} {b : ZMod e} {T : Finset (ZMod e)} (he : 17 ≤ e) (heOdd : Odd e) (hb0 : b ≠ 0)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e)
    (htail : ∀ c ∈ T, LabelTail U S e c C.val) :
    P (37 / 84) ≤ 3 / 28 := by
  obtain ⟨-, hls, hC, hCs, hbase, hcutoff⟩ := smallClass_bounds hlC
  have hmiss : ¬ e ∣ 4620 := by
    intro hdiv
    obtain ⟨n, hn, hnc⟩ := (hb.and hclass).exists
    exact hb0 (hn ▸ (ZMod.natCast_eq_zero_iff n e).mpr (hdiv.trans hnc))
  by_cases h199 : e ≤ 199
  · obtain ⟨i, rfl, hvalid⟩ := boundedIndex_of_mem hlC he h199 heOdd hmiss
    apply profile_le_of_halfSupport_boundedRankCaps hP (by norm_num) (by norm_num) ha hls hC hCs
      hb hclass T hT₀ hT htail i.arity hvalid.pairLower hvalid.repeatOK hvalid.pairOK
    intro ν hν
    unfold boundedRankReceiverEnvelope
    apply (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < i.e))).mpr
    simpa only [mul_comm] using hvalid.ceiling ν hν
  · have he201 : 201 ≤ e := by obtain ⟨k, hk⟩ := heOdd; omega
    exact profile_le_of_halfSupport_largeRankCap hP (by norm_num) (by norm_num) ha hbase hcutoff
      hC hCs (by norm_num) he201 (by norm_num) heOdd hb
      (hclass.mono fun _ h => (by norm_num : 105 ∣ 4620).trans h) T hT₀ hT htail
      fun z hz => largeEnvelope_of_mem hlC hz.1 hz.2

end Erdos361.Row6
