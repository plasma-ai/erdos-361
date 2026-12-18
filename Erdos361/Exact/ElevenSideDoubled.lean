module

public import Erdos361.Exact.ElevenSideData
import Erdos361.Exact.ElevenSideCensus
import all Erdos361.UpperBound.Rows.Row21.DoubledGate
import Erdos361.UpperBound.Anchors.A1.Labels
import Erdos361.UpperBound.Rows.Row26.GateRanks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict doubled-window comparisons on the order-eleven ramp -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared A15 Row21 Row26 Certificates.Row21Doubled

/-- Raise the minimum in the rank certificate to the actual least scale.
The zero label alone saves the increase, divided by the quotient order. -/
private theorem eleven_side_rank_cost {a s : ℝ} {e : ℕ}
    (hs : 3 / 10 < s) (ha : s / 11 ≤ a) (he : 9 ≤ e)
    (hwidth : RankWidthCapAt 420 (11 / 500) s (Row21.bound s) e) :
    ∃ v : ℝ, 0 ≤ v ∧ v < Row21.bound s ∧ RankWidthCapAt 420 a s v e := by
  have he' : (0 : ℝ) < e := Nat.cast_pos.mpr (by omega)
  have ha' : 11 / 500 < a := by linarith
  let v := max 0 (Row21.bound s - (a - 11 / 500) / e)
  refine ⟨v, le_max_left _ _, max_lt (by unfold Row21.bound; linarith)
    (sub_lt_self _ (div_pos (sub_pos.mpr ha') he')), ?_⟩
  intro ho m first hm hmin hmax hword
  have h := hwidth ho m first hm (fun j hj => ha'.le.trans (hmin j hj)) hmax
    (fun ranks hr hcost => (add_le_add_right ha'.le _).trans (hword ranks hr hcost))
  have hv : Row21.bound s - (a - 11 / 500) / e ≤ v := le_max_right _ _
  have hpay := (le_div_iff₀ he').mp (show Row21.bound s - v ≤ (a - 11 / 500) / e by linarith)
  linarith only [h, hpay]

/-- Above seven twenty-thirds the remaining layer uses at most five ninths
of its sites. This is strict against the ramp even at the right endpoint. -/
private theorem eleven_side_layer {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e : ℕ} (hP : StandingProfile U S P a) (he : 9 ≤ e) (ha : 0 ≤ a)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140) (L : Finset (ZMod e)) (b : ZMod e)
    (hL : 2 * L.card + 1 = e) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ r ∈ L, ProfileTail U S (1 : ZMod e) r (1 / 2 - a))
    (hcap : P (7 / 23) ≤ 33 / 598) : P s < Row21.bound s := by
  let _ : NeZero e := ⟨by omega⟩
  have htail' : ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod e) ∈ L → (1 - s) * n ≤ z → z ∈ S n := by
    have h := L.eventually_all.mpr fun r hr => htail r hr (1 / 10) (by norm_num)
    filter_upwards [h] with n hn z hz hzH
    exact hn _ hz z (one_mul _) ((mul_le_mul_of_nonneg_right (by linarith)
      (Nat.cast_nonneg n)).trans hzH)
  have h := A1.layer_le_card hP hb htail' (by norm_num : (0 : ℝ) ≤ 7 / 23)
    hs₀ (by linarith) le_rfl
  rw [A1.card_filter_sub_notMem] at h
  have hcard : (9 : ℝ) * ((e - L.card : ℕ) : ℝ) ≤ 5 * e := by
    exact_mod_cast (show 9 * (e - L.card) ≤ 5 * e by omega)
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr (by omega)
  have hmul := mul_le_mul_of_nonneg_right hcard (sub_nonneg.mpr hs₀)
  have hstrip : P s - P (7 / 23) ≤ (5 / 9) * (s - 7 / 23) :=
    (mul_le_mul_iff_of_pos_right heR).mp (by nlinarith only [h, hmul])
  unfold Row21.bound
  linarith only [hcap, hstrip, hs₁]

/-- For orders other than eleven use the rank saving or the fixed upper
bound on the initial layer. -/
private theorem eleven_side_doubled_other {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {e : ℕ} (D : ElevenSideData U S P a s) (ha : s / 11 ≤ a)
    (he₀ : 9 ≤ e) (he420 : ¬ e ∣ 420) (he₁₁ : e ≠ 11)
    (L : Finset (ZMod e)) (b : ZMod e) (hL₀ : 0 ∈ L) (hL : 2 * L.card + 1 = e)
    (hmiss : b ∉ L + L) (hcontracted : ContractedTailRanks L b)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ r ∈ L, ProfileTail U S (1 : ZMod e) r (1 / 2 - a)) :
    P s < Row21.bound s := by
  by_cases he : e ∈ specialOrders
  · rcases le_total s (7 / 23) with hs | hs
    · by_cases he₉ : e = 9
      · subst e
        have h := lowDoubledNine D.hP D.hD (by linarith [D.hl]) D.hb L b hL₀ hL hmiss hb htail
        exact ((D.hT hs).not_ge h).elim
      have h := existing_special_cap he he₉ he₁₁ U S P a (max s (133 / 440))
        D.hP D.hD (by linarith [D.hl]) (le_max_right _ _) (max_le hs (by norm_num))
        L b hL₀ hL hmiss hcontracted hb htail
      refine ((profile_monotone D.hP.toIsProfile (le_max_left _ _)).trans h).trans_lt ?_
      unfold Row26.bound Row21.bound
      rcases max_choice s (133 / 440) with h | h <;> rw [h] <;> linarith only [D.hl]
    refine eleven_side_layer D.hP he₀ D.ha.le hs D.hu L b hL hb htail ?_
    by_cases he₉ : e = 9
    · subst e
      exact (lowDoubledNine D.hP D.hD (by linarith [D.hl]) D.hb L b hL₀ hL hmiss hb
        htail).trans (by norm_num)
    have h := existing_special_cap he he₉ he₁₁ U S P a (7 / 23) D.hP D.hD
      (by linarith [D.hl]) (by norm_num) le_rfl L b hL₀ hL hmiss hcontracted hb htail
    exact h.trans (by norm_num [Row26.bound])
  have hodd : Odd e := ⟨L.card, by omega⟩
  have hwidth : RankWidthCapAt 420 (11 / 500) s (Row21.bound s) e := by
    rcases lt_or_ge e 301 with hsmall | hlarge
    · exact rank_width_bounded D.hl.le D.hu (mem_rankOrders he₀ hsmall hodd he420 he)
    · exact rank_width_large D.hl.le D.hu hlarge
  obtain ⟨v, hv, hv', hcap⟩ := eleven_side_rank_cost D.hl ha he₀ hwidth
  exact (profile_le_of_rankWidths D.hP D.hD le_rfl D.ha (by linarith [D.hl])
    (by linarith [D.hu]) hv hcap L b hL₀ hL hcontracted hb htail).trans_lt hv'

/-- Equality on the order-eleven ramp forces the doubled pair cap at
every scale from s/11 through the terminal scale. -/
theorem eleven_side_doubled {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : ElevenSideData U S P a s) (ha : s / 11 ≤ a) :
    WindowPairCap P a := by
  intro t u ht hu hbudget
  by_contra! hle
  obtain ⟨e, L, b, he₀, he420, hL₀, hL, hmiss, hcontracted, hb, htail⟩ :=
    moving_contracted_tails D.hP D.hD D.ha ht hu hbudget hle
  apply D.hm.not_lt
  by_cases he : e = 11
  · subst e
    exact eleven_side_census D.hP D.hl D.hu ha D.hb D.hlow L b hL₀ hL hmiss hb htail
  exact eleven_side_doubled_other D ha he₀ he420 he L b hL₀ hL hmiss hcontracted hb htail

end Erdos361.Reciprocal
