module

public import Erdos361.Certificates.Row21Doubled.Ranks
public import Erdos361.UpperBound.Rows.Row21.DoubledSmall
public import Erdos361.UpperBound.Rows.Row21.DoubledRanks
import Erdos361.UpperBound.Rows.Row21.Top
import Erdos361.UpperBound.Rows.Row21.TripledGate

import Erdos361.Certificates.Row26Doubled.SpecialNineteen
import Erdos361.UpperBound.Anchors.A1.Labels
import Erdos361.UpperBound.Anchors.A15.DoubledEleven
import Erdos361.UpperBound.Anchors.A15.DoubledProfile
import Erdos361.UpperBound.Rows.Row26.GateReflected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The Row 21 moving doubled gate at contracted orders -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row21

open Shared A15 Row26 Certificates.Row21Doubled Certificates.Row26Doubled

/-- The label-specific comparisons in the moving doubled gate. -/
def SpecialDoubledTailCap : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s : ℝ) (e : ℕ),
    e ∈ Certificates.Row21Doubled.specialOrders → StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) →
    11 / 500 ≤ a → a ≤ 327 / 5000 → 3 / 10 ≤ s → s ≤ 7 / 23 →
    ((e = 11 ∧ (a < 27 / 1000 ∨ 1863 / 6160 < s)) ∨ (e ≠ 9 ∧ e ≠ 11 ∧ a < 133 / 5720)) →
    ∀ (L : Finset (ZMod e)) (b : ZMod e), 0 ∈ L → 2 * L.card + 1 = e → b ∉ L + L →
      ContractedTailRanks L b → (∀ᶠ n : ℕ in U, (n : ZMod e) = b) →
      (∀ r ∈ L, ProfileTail U S (1 : ZMod e) r (1 / 2 - a)) → P s ≤ bound s

private theorem existing_special_cap {e : ℕ} (he : e ∈ specialOrders) (he₉ : e ≠ 9) (he₁₁ : e ≠ 11) :
    MovingTailCapOn 420 e := by
  simp only [specialOrders, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact (he₉ rfl).elim
  · exact (he₁₁ rfl).elim
  · exact movingTailCap_of_prime_on (by decide) (by decide) (by decide) special_ok_13_1 reflectedCap_thirteen
  · exact movingTailCap_of_prime_on (by decide) (by decide) (by decide) special_ok_17_1
      (reflectedCap_of_absent fun b L A h => by simp [specialReflected] at h)
  · exact movingTailCap_of_prime_on (by decide) (by decide) (by decide) special_ok_19_1
      (reflectedCap_of_absent fun b L A h => by simp [specialReflected] at h)

private theorem existing_bound_le {s : ℝ} (hs₀ : 3 / 10 ≤ s) :
    Row26.bound (max s (133 / 440)) ≤ bound s := by
  unfold Row26.bound bound
  rcases le_total s (133 / 440) with h | h
  · rw [max_eq_right h]
    linarith only [hs₀]
  · rw [max_eq_left h]
    linarith only [hs₀]

private theorem eleven_lower_cutoffs {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) (ha : 27 / 1000 ≤ a)
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 1863 / 6160) (L : Finset (ZMod 11)) (b : ZMod 11)
    (hL₀ : 0 ∈ L) (hL : 2 * L.card + 1 = 11) (hmiss : b ∉ L + L)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b)
    (htail : ∀ r ∈ L, ProfileTail U S (1 : ZMod 11) r (1 / 2 - a)) : P s ≤ bound s := by
  have hanchor := profile_le_of_eleven_doubled_tail hP ha L b hL₀ hL hmiss hb htail
  have htail' : ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod 11) ∈ L → (1 - s) * n ≤ z → z ∈ S n := by
    have h := L.eventually_all.mpr fun r hr => htail r hr (1 / 10) (by norm_num)
    filter_upwards [h] with n hn z hz hzH
    exact hn _ hz z (one_mul _) ((mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hzH)
  have h := A1.layer_le_card hP hb htail'
    (by norm_num : (0 : ℝ) ≤ 921 / 3080) (by linarith) (by linarith) le_rfl
  have hcard : 11 - L.card = 6 := by omega
  rw [A1.card_filter_sub_notMem, hcard] at h
  unfold bound
  push_cast at h
  linarith only [hanchor, h, hs₁]

private theorem moving_contracted_tails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t u : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (ha₀ : 0 < a) (ht : 0 ≤ t) (hu : 0 ≤ u) (hbudget : 2 * (t + u) ≤ 1 + a)
    (hex : a / 2 < windowMass P a t + windowMass P a u) :
    ∃ (e : ℕ) (L : Finset (ZMod e)) (b : ZMod e), 9 ≤ e ∧ ¬ e ∣ 420 ∧
      0 ∈ L ∧ 2 * L.card + 1 = e ∧ b ∉ L + L ∧ ContractedTailRanks L b ∧
      (∀ᶠ n : ℕ in U, (n : ZMod e) = b) ∧
      ∀ r ∈ L, ProfileTail U S (1 : ZMod e) r (1 / 2 - a) := by
  obtain ⟨e, L, b, θ, he₀, he420, hL₀, hL, hmiss, hcontracted, hθ, hraw⟩ :=
    exists_contracted_doubled_tails_of_excess hP (leastPositive_actualPeriod hP ha₀) hD ht hu
      hbudget hex
  have hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b := hraw.mono fun _ h => h.2.1
  have htail (r : ZMod e) (hr : r ∈ L) : ProfileTail U S (1 : ZMod e) r (1 / 2 - a) := by
    intro ε hε
    filter_upwards [hraw, hθ.eventually (gt_mem_nhds hε), hP.le_atTop (eventually_gt_atTop 0)] with
      n hn hθn hn₀
    intro z hz hzH
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have herr := (div_lt_iff₀ hnR).mp hθn
    have hstart : t + u - 3 * a / 2 ≤ (1 / 2 : ℝ) - a := by linarith only [hbudget]
    have hz' : (z : ZMod e) = r := by simpa only [one_mul] using hz
    exact hn.2.2 z (by rw [hz']; exact hr)
      (by linarith only [hzH, herr, mul_le_mul_of_nonneg_right hstart hnR.le])
  exact ⟨e, L, b, he₀, he420, hL₀, hL, hmiss, hcontracted, hb, htail⟩

/-- The rank comparisons close every contracted order outside the five special orders. -/
theorem doubledGate_of_special (hspecial : SpecialDoubledTailCap) : DoubledGate (11 / 500) := by
  intro U S P a s hP hclass ha ha₁ hs₀ hs₁ hex t u ht _ hu _ hbudget
  by_contra hle
  have ha₀ : 0 < a := (by norm_num : (0 : ℝ) < 11 / 500).trans_le ha
  have h420 := hclass.mono fun _ h => h.1
  obtain ⟨e, L, b, he₀, he420, hL₀, hL, hmiss, hcontracted, hb, htail⟩ :=
    moving_contracted_tails hP h420 ha₀ ht hu hbudget (not_le.mp hle)
  apply hex.not_ge
  by_cases he : e ∈ specialOrders
  · by_cases he₉ : e = 9
    · subst e
      have h := lowDoubledNine hP h420 ha ha₁ L b hL₀ hL hmiss hb htail
      have hmono := profile_monotone hP.toIsProfile hs₁
      unfold bound
      linarith only [h, hmono, hs₀]
    by_cases he₁₁ : e = 11
    · subst e
      by_cases hclosed : 27 / 1000 ≤ a ∧ s ≤ 1863 / 6160
      · exact eleven_lower_cutoffs hP hclosed.1 hs₀ hclosed.2 L b hL₀ hL hmiss hb htail
      have hopen : a < 27 / 1000 ∨ 1863 / 6160 < s := by
        simpa only [not_and_or, not_le] using hclosed
      exact hspecial U S P a s 11 he hP h420 ha ha₁ hs₀ hs₁ (Or.inl ⟨rfl, hopen⟩) L b
        hL₀ hL hmiss hcontracted hb htail
    by_cases ha' : 133 / 5720 ≤ a
    swap
    · exact hspecial U S P a s e he hP h420 ha ha₁ hs₀ hs₁ (Or.inr ⟨he₉, he₁₁, lt_of_not_ge ha'⟩)
        L b hL₀ hL hmiss hcontracted hb htail
    have hcap := existing_special_cap he he₉ he₁₁
    have h := hcap U S P a (max s (133 / 440)) hP h420 ha' (le_max_right _ _)
      (max_le hs₁ (by norm_num)) L b hL₀ hL hmiss hcontracted hb htail
    exact (profile_monotone hP.toIsProfile (le_max_left _ _)).trans (h.trans (existing_bound_le hs₀))
  have hodd : Odd e := ⟨L.card, by omega⟩
  have hwidth : RankWidthCapAt 420 (11 / 500) s (bound s) e := by
    rcases lt_or_ge e 301 with hsmall | hlarge
    · exact rank_width_bounded hs₀ (by linarith) (mem_rankOrders he₀ hsmall hodd he420 he)
    · exact rank_width_large hs₀ (by linarith) hlarge
  exact profile_le_of_rankWidths hP h420 ha (by norm_num) (by linarith) (by linarith)
    (by unfold bound; linarith) hwidth L b hL₀ hL hcontracted hb htail

/-- The remaining low scales lie in the independently proved eleventh wedge.
Above those scales only order eleven at the upper cutoffs needs the fixed-width census. -/
theorem specialDoubledTailCap : SpecialDoubledTailCap := by
  intro U S P a s e _ hP hD ha ha₁ hs₀ hs₁ hbranch L b hL₀ hL hmiss _ hb htail
  by_cases ha' : a < 27 / 1000
  · have hpos : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) := by
      filter_upwards [hP.scale.eventually (lt_mem_nhds (show (0 : ℝ) < a by linarith))] with n hn
      exact Nat.pos_of_ne_zero fun hz => (by simp [hz] at hn)
    have htrip : TripledGateOn s (11 / 500) (s / 11) :=
      tripledGate hs₀ (by linarith) (by norm_num) (by linarith)
    have htop : TopGateOn s (11 / 500) (s / 11) :=
      topGate hs₀ (by linarith) (by norm_num) (by linarith)
    exact (lowEleven hs₀ (by linarith) htrip htop).profile_le hP (hD.and hpos) ha (by linarith)
  have ha₂ : 27 / 1000 ≤ a := le_of_not_gt ha'
  rcases hbranch with ⟨rfl, h | h⟩ | ⟨_, _, h⟩
  · exact (ha' h).elim
  · exact upperDoubledEleven hP hD ha₂ ha₁ h.le hs₁ L b hL₀ hL hmiss hb htail
  · linarith

/-- The moving doubled gate holds across the full left scale range. -/
theorem doubledGate : DoubledGate (11 / 500) := doubledGate_of_special specialDoubledTailCap

/-- A contracted label support pays for the layer above `7/23` at rate at most `5/9`. -/
private theorem right_layer_of_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e : ℕ} (hP : StandingProfile U S P a) (he : 9 ≤ e) (ha : 0 ≤ a)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140) (L : Finset (ZMod e)) (b : ZMod e)
    (hL : 2 * L.card + 1 = e) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ r ∈ L, ProfileTail U S (1 : ZMod e) r (1 / 2 - a))
    (hcap : P (7 / 23) ≤ 33 / 598) : P s ≤ bound s := by
  let _ : NeZero e := ⟨by omega⟩
  have htail' : ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod e) ∈ L → (1 - s) * n ≤ z → z ∈ S n := by
    have h := L.eventually_all.mpr fun r hr => htail r hr (1 / 10) (by norm_num)
    filter_upwards [h] with n hn z hz hzH
    exact hn _ hz z (one_mul _) ((mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hzH)
  have h := A1.layer_le_card hP hb htail' (by norm_num : (0 : ℝ) ≤ 7 / 23)
    hs₀ (by linarith) le_rfl
  rw [A1.card_filter_sub_notMem] at h
  have hcard : (9 : ℝ) * ((e - L.card : ℕ) : ℝ) ≤ 5 * e := by
    exact_mod_cast (show 9 * (e - L.card) ≤ 5 * e by omega)
  have heR : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
  have hmul := mul_le_mul_of_nonneg_right hcard (sub_nonneg.mpr hs₀)
  have hstrip : P s - P (7 / 23) ≤ (5 / 9) * (s - 7 / 23) :=
    (mul_le_mul_iff_of_pos_right heR).mp (by nlinarith only [h, hmul])
  unfold bound
  linarith only [hcap, hstrip, hs₁]

/-- The doubled-window gate at the right cutoffs from the eleventh wedge through the terminal
scale. The ordinary rank costs extend to `43/140`, and only order eleven needs its own
census there. -/
theorem rightDoubledGate {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140) (ha : s / 11 ≤ a) (ha₁ : a ≤ 327 / 5000)
    (hex : bound s < P s) : WindowPairCapUpTo P a s := by
  intro t u ht _ hu _ hbudget
  by_contra! hle
  have ha₀ : 0 < a := by linarith
  obtain ⟨e, L, b, he₀, he420, hL₀, hL, hmiss, hcontracted, hb, htail⟩ :=
    moving_contracted_tails hP hD ha₀ ht hu hbudget hle
  apply hex.not_ge
  by_cases he : e ∈ specialOrders
  · by_cases he₉ : e = 9
    · subst e
      exact right_layer_of_tail hP he₀ ha₀.le hs₀ hs₁ L b hL hb htail
        ((lowDoubledNine hP hD (by linarith) ha₁ L b hL₀ hL hmiss hb htail).trans (by norm_num))
    by_cases he₁₁ : e = 11
    · subst e
      exact rightDoubledEleven hP hD (by linarith) ha₁ hs₀ hs₁ L b hL₀ hL hmiss hb htail
    have h := existing_special_cap he he₉ he₁₁ U S P a (7 / 23) hP hD (by linarith)
      (by norm_num) le_rfl L b hL₀ hL hmiss hcontracted hb htail
    exact right_layer_of_tail hP he₀ ha₀.le hs₀ hs₁ L b hL hb htail
      (h.trans (by norm_num [Row26.bound]))
  have hodd : Odd e := ⟨L.card, by omega⟩
  have hwidth : RankWidthCapAt 420 (11 / 500) s (bound s) e := by
    rcases lt_or_ge e 301 with hsmall | hlarge
    · exact rank_width_bounded (by linarith) hs₁ (mem_rankOrders he₀ hsmall hodd he420 he)
    · exact rank_width_large (by linarith) hs₁ hlarge
  exact profile_le_of_rankWidths hP hD (by linarith) (by norm_num) (by linarith) (by linarith)
    (by unfold bound; linarith) hwidth L b hL₀ hL hcontracted hb htail

end Erdos361.Row21
