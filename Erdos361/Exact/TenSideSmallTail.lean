module

public import Erdos361.Exact.TenSideSmallData
public import Erdos361.UpperBound.Rows.Row26.GateRanks
import Erdos361.UpperBound.Rows.Row26.GateComposite
import Erdos361.UpperBound.Rows.Row26.GateLarge
import Erdos361.UpperBound.Rows.Row26.GateOrdinary
import all Erdos361.UpperBound.Rows.Row26.GateReflected
import all Erdos361.UpperBound.Rows.Row26.GateRight
import Erdos361.UpperBound.Rows.Row26.GateRightBase
import Erdos361.Certificates.Row26Doubled.SpecialNineteen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict contracted-tail bounds on the order-thirteen ramp

A rank certificate at a later cutoff saves at least the intervening
width on the zero label. Above seven twenty-thirds count only the
available labels in the last layer.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared A15 Row26 Certificates.Row26Doubled

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Apply the rank comparison at the actual cutoff, keeping the
saving from the width of the zero label. -/
private theorem ten_side_rank_saving {e : ℕ} {c : ℝ}
    (D : TenSideSmallData U S P a s) (ha : 133 / 5720 ≤ a) (he : 9 ≤ e)
    (hc : 133 / 440 < c) (hs : s ≤ c) (hw : MixedRankWidthCap c (3 / 55) e)
    (L : Finset (ZMod e)) (b : ZMod e) (hL₀ : 0 ∈ L) (hL : 2 * L.card + 1 = e)
    (hcontracted : ContractedTailRanks L b) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ r ∈ L, ProfileTail U S (1 : ZMod e) r (1 / 2 - a)) : False := by
  have he' : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
  let v := max 0 (3 / 55 - (c - s) / e)
  have hcap : RankWidthCapAt 4620 (133 / 5720) s v e := by
    intro ho m first hm hmin hmax hword
    rw [show (1 / 2 + 133 / 5720 : ℝ) = 2993 / 5720 by norm_num] at hword
    have h := hw ho m first hm hmin (fun j hj => (hmax j hj).trans hs) hword
    have hsum : ∑ j ∈ Finset.Icc 1 m, (s - first j) ≤
        ∑ j ∈ Finset.Icc 1 m, (c - first j) :=
      Finset.sum_le_sum fun _ _ => sub_le_sub hs le_rfl
    have hv : 3 / 55 - (c - s) / e ≤ v := le_max_right _ _
    have hsave := (le_div_iff₀ he').mp (show 3 / 55 - v ≤ (c - s) / e by linarith)
    linarith only [h, hsum, hsave]
  have h := profile_le_of_rankWidths D.hP D.hD ha (by norm_num) (by linarith [D.hl])
    (by linarith [D.hu]) (le_max_left _ _) hcap L b hL₀ hL hcontracted hb htail
  rcases le_max_iff.mp h with h | h
  · linarith only [h, D.hl, D.hm]
  have hn := div_nonneg (sub_nonneg.mpr hs) he'.le
  have hsc : s < c := by linarith only [D.hl, D.hm, hc, h, hn]
  linarith only [D.hl, D.hm, h, div_pos (sub_pos.mpr hsc) he']

/-- Ordinary and composite orders use the lower certificate up to its
cutoff, then the upper certificate at the join. -/
theorem ten_side_small_rank {e : ℕ} (D : TenSideSmallData U S P a s)
    (ha : 133 / 5720 ≤ a) (he : 9 ≤ e) (hd : ¬ e ∣ 4620)
    (hne : e ∉ ([9, 13, 17, 19] : List ℕ))
    (L : Finset (ZMod e)) (b : ZMod e) (hL₀ : 0 ∈ L) (hL : 2 * L.card + 1 = e)
    (hmiss : b ∉ L + L) (hcontracted : ContractedTailRanks L b)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ r ∈ L, ProfileTail U S (1 : ZMod e) r (1 / 2 - a)) : False := by
  have hodd : Odd e := ⟨L.card, by omega⟩
  rcases le_or_gt s (303 / 1000) with hs | hs
  · by_cases hlarge : 301 ≤ e
    · exact ten_side_rank_saving D ha he (by norm_num) hs
        (large_mixedRankWidthCap (by norm_num) (by norm_num) (by norm_num) hlarge)
        L b hL₀ hL hcontracted hb htail
    have hw : MixedRankWidthCap (7 / 23) (3 / 55) e := by
      by_cases hcomp : e ∈ compositeOrders
      · exact composite_mixedRankWidthCap hcomp
      have hexc : e ∉ exceptionalOrders := by
        intro h
        simp only [exceptionalOrders, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact hne (by decide) | exact hcomp (by decide)
      have hmod : 4620 % e ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
      apply ordinary_mixedRankWidthCap
      refine List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨he, by omega⟩, ?_⟩
      simp [Nat.odd_iff.mp hodd, hmod, hexc]
    exact ten_side_rank_saving D ha he (by norm_num) (by linarith) hw
      L b hL₀ hL hcontracted hb htail
  have hleft := right_left_cap he hodd hd hne
    U S P a D.hP D.hD ha L b hL₀ hL hmiss hcontracted hb htail
  rcases le_or_gt s (7 / 23) with h | h
  · linarith only [hs, D.hm, hleft, profile_monotone D.hP.toIsProfile h]
  have hpos : 0 < e := by omega
  have hratio : ((e - L.card : ℕ) : ℝ) / e ≤ 5 / 9 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hpos)).mpr
    rw [Nat.cast_sub (by omega : L.card ≤ e)]
    have hcard : 2 * (L.card : ℝ) + 1 = e := by exact_mod_cast hL
    have he' : (9 : ℝ) ≤ e := by exact_mod_cast he
    linarith only [hcard, he']
  have hright := rightLayer_le D.hP hpos ha h.le D.hu.le hb htail
  linarith only [D.hm, D.hu, hleft, hright, mul_le_mul_of_nonneg_right hratio (sub_nonneg.mpr h.le)]

/-- Special orders on the right use their own caps at the join. -/
theorem ten_side_small_right {e : ℕ} (D : TenSideSmallData U S P a s)
    (ha : 133 / 5720 ≤ a) (hs : 7 / 23 ≤ s) (he : e ∈ ([9, 13, 17, 19] : List ℕ))
    (L : Finset (ZMod e)) (b : ZMod e) (hL₀ : 0 ∈ L) (hL : 2 * L.card + 1 = e)
    (hmiss : b ∉ L + L) (hcontracted : ContractedTailRanks L b)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ r ∈ L, ProfileTail U S (1 : ZMod e) r (1 / 2 - a)) : False := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  have hleft : P (7 / 23) ≤ specialJoinBound e := by
    rcases he with rfl | rfl | rfl | rfl
    · have hc := specialTailCap_nine_on (modulus := 4620) (lo := 133 / 440) (v := fun _ => 3 / 55)
        (by decide) (by intro _ _; norm_num) reflectedCap_nine_low
      exact hc U S P a (7 / 23) D.hP D.hD ha (by norm_num) le_rfl L b hL₀ hL hmiss hcontracted
        hb htail
    · have hc := specialTailCap_of_prime_on (modulus := 4620) (lo := 7 / 23)
        (v := fun _ => 37553 / 684112) (by decide : Nat.Prime 13) (by decide) (by decide)
        special_ok_13_1 (by intro _ _; norm_num) reflectedCap_thirteen_at_join
      exact hc U S P a (7 / 23) D.hP D.hD ha le_rfl le_rfl L b hL₀ hL hmiss hcontracted hb htail
    · have hc := specialTailCap_of_prime_on (modulus := 4620) (lo := 7 / 23)
        (v := fun _ => 3 / 55) (by decide : Nat.Prime 17) (by decide) (by decide) special_ok_17_1
        (by intro _ _; norm_num)
        (reflectedCapOn_of_absent fun _ _ _ h => by simp [specialReflected] at h)
      exact hc U S P a (7 / 23) D.hP D.hD ha le_rfl le_rfl L b hL₀ hL hmiss hcontracted hb htail
    · have hc := specialTailCap_of_prime_on (modulus := 4620) (lo := 7 / 23)
        (v := fun _ => 3 / 55) (by decide : Nat.Prime 19) (by decide) (by decide) special_ok_19_1
        (by intro _ _; norm_num)
        (reflectedCapOn_of_absent fun _ _ _ h => by simp [specialReflected] at h)
      exact hc U S P a (7 / 23) D.hP D.hD ha le_rfl le_rfl L b hL₀ hL hmiss hcontracted hb htail
  have h := rightLayer_le D.hP (by omega) ha hs D.hu.le hb htail
  rw [D.hm, show e - L.card = (e + 1) / 2 by omega] at h
  rcases he with rfl | rfl | rfl | rfl <;>
    norm_num [specialJoinBound] at hleft h <;> linarith only [hleft, h, D.hu]

end Erdos361.Reciprocal
