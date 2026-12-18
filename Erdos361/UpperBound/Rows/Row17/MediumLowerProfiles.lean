module

public import Erdos361.UpperBound.Rows.Row17.MediumLowerPacking
import Erdos361.Certificates.Row17MediumLower.Sound
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Erdos361.UpperBound.Rows.Row17.MediumLowerGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Fourfold and mixed limiting bounds for the lower medium band -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row17

open A10 (mixedLabels mixedLabels_mono mixed_const_or_tendsto seven_le_of_not_dvd_sixty)
open Certificates.Row17MediumLower

private theorem rate_le {k e : ℕ} {w : ℝ} (he : 0 < e) (h : (k : ℝ) ≤ w * e) :
    (k : ℝ) / e ≤ w :=
  (div_le_iff₀ (Nat.cast_pos.mpr he)).mpr h

/-- The universal fourfold rate and the strengthened bound obtained on each
kind of stabilizer-index sequence. -/
theorem LowerCutoffs.middle_caps {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a τ : ℝ} (hP : StandingProfile U S P a) (D : LowerCutoffs U S P a τ)
    (h60 : ∀ᶠ n in U, 60 ∣ n) :
    windowMass P a (τ - a) ≤ (2 / 7) * a ∧
      (windowMass P a (τ - 2 * a) ≤ (2 / 7) * max 0 (τ - 3 * a) ∨
        windowMass P a (τ - a) ≤ a / 4) := by
  classical
  let f (n : ℕ) := Classical.epsilon (LowerFourRanks (S n) n (D.x n) (D.T₁ n))
  have hF : ∀ᶠ n in U, LowerFourRanks (S n) n (D.x n) (D.T₁ n) (f n) := by
    have hx := D.period.tendsto.eventually (lt_mem_nhds D.period.pos)
    filter_upwards [D.period.mem, hx, D.budgets, hP.omits] with n hS hpos hb hnot
    have hp : 0 < D.x n := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_div] at hpos
      exact (lt_irrefl 0) hpos
    exact Classical.epsilon_spec (exists_lowerFourRanks hnot hS hp hb.2.2.1)
  constructor
  · apply le_of_tendsto_of_tendsto D.mass₁ (D.period.tendsto.const_mul (2 / 7 : ℝ))
    filter_upwards [hF, h60] with n hf hn
    obtain ⟨_, he, hno, hK, hcap⟩ := hf
    have H : ¬ f n ∣ 60 := fun h => hno (h.trans hn)
    exact (phase_le_of_card (n := n) he hcap).trans (mul_le_mul_of_nonneg_right
      (fourfold_rate (seven_le_of_not_dvd_sixty he H) H hK) (by positivity))
  rcases mixed_const_or_tendsto U f with ⟨j, hj⟩ | hj
  · left
    have hF' : ∀ᶠ n in U, LowerFourRanks (S n) n (D.x n) (D.T₁ n) j := by
      filter_upwards [hF, hj] with n hf hEq
      simpa only [hEq] using hf
    obtain ⟨n, hs, hn⟩ := (hF'.and h60).exists
    have hpos := hs.2.1
    have hno : ¬ j ∣ 60 := fun h => hs.2.2.1 (h.trans hn)
    let k := (j + 2) / 4
    have hK : 4 * k ≤ j + 2 := by
      simpa only [Nat.mul_comm] using Nat.div_mul_le_self (j + 2) 4
    have hr := fourfold_rate (seven_le_of_not_dvd_sixty hpos hno) hno hK
    have hcap : ∀ᶠ n in U, (mixedLabels (S n) (D.x n) (D.T₂ n) j).card ≤ k := by
      filter_upwards [hF'] with n hf
      apply (Finset.card_le_card (mixedLabels_mono _ _ _ (D.nested n).2.1)).trans
      exact (Nat.le_div_iff_mul_le (by decide)).mpr (by
        simpa only [Nat.mul_comm] using hf.2.2.2.1)
    exact (D.bottom_le_of_card hP hpos (hF'.mono fun _ h => h.1) hcap).trans
      (mul_le_mul_of_nonneg_right hr (le_max_left _ _))
  · right
    have hr := (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)).comp hj
    have hc : Tendsto (fun n => ((1 / 4 : ℝ) + (1 / 2 : ℝ) / f n) *
        ((D.x n : ℝ) / n)) U (𝓝 (a / 4)) := by
      convert ((tendsto_const_nhds (x := (1 / 4 : ℝ))).add hr).mul D.period.tendsto using 1 <;>
        simp [div_eq_mul_inv, mul_comm]
    apply le_of_tendsto_of_tendsto D.mass₁ hc
    filter_upwards [hF] with n hf
    obtain ⟨_, he, _, hK, hcap⟩ := hf
    have hR : (4 : ℝ) * (mixedLabels (S n) (D.x n) (D.T₁ n) (f n)).card ≤ (f n : ℝ) + 2 :=
      by exact_mod_cast hK
    have hFrac := rate_le he (k := (mixedLabels (S n) (D.x n) (D.T₁ n) (f n)).card)
      (w := 1 / 4 + (1 / 2 : ℝ) / f n) (by
      have heR : (f n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
      rw [add_mul, div_mul_cancel₀ _ heR]
      linarith only [hR])
    exact (phase_le_of_card (n := n) he hcap).trans
      (mul_le_mul_of_nonneg_right hFrac (by positivity))

/-- The mixed word always supplies the cap on the first two windows. In the
upper half of the minimum band it also closes the whole count whenever the
fourfold index diverges. -/
theorem LowerCutoffs.mixed_caps {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s τ : ℝ} (hP : StandingProfile U S P a) (D : LowerCutoffs U S P a τ)
    (h60 : ∀ᶠ n in U, 60 ∣ n) (hτ : τ = max s (3 * a))
    (hs₀ : 13 / 36 ≤ s) (hs₁ : s ≤ 3 / 8) (ha₀ : 1 / 10 ≤ a) (ha₁ : a ≤ 1 / 8)
    (hFour : windowMass P a (τ - a) ≤ (2 / 7) * a) :
    let v₀ := windowMass P a τ
    let v₁ := windowMass P a (τ - a)
    let v₂ := windowMass P a (τ - 2 * a)
    v₀ + v₁ ≤ (37 / 56) * a ∧
      (1 / 9 ≤ a → v₁ ≤ a / 4 → v₀ + v₁ + v₂ ≤ (3 * s - 1 / 2) / 7) := by
  classical
  dsimp only
  let v₀ := windowMass P a τ
  let v₁ := windowMass P a (τ - a)
  let v₂ := windowMass P a (τ - 2 * a)
  change v₀ + v₁ ≤ (37 / 56) * a ∧
    (1 / 9 ≤ a → v₁ ≤ a / 4 → v₀ + v₁ + v₂ ≤ (3 * s - 1 / 2) / 7)
  have ha : 0 ≤ a := by linarith only [ha₀]
  have hτmax : τ ≤ 3 / 8 := by rw [hτ]; exact max_le hs₁ (by linarith only [ha₁])
  have hrEq : max 0 (τ - 3 * a) = max 0 (s - 3 * a) := by
    rcases le_total s (3 * a) with h | h
    · rw [hτ, max_eq_right h, sub_self, max_self, max_eq_left (sub_nonpos.mpr h)]
    · rw [hτ, max_eq_left h]
  let E (n : ℕ) := Classical.epsilon (LowerMixedRanks (S n) n (D.x n) (D.T₀ n) (D.T₁ n))
  have hE : ∀ᶠ n in U, LowerMixedRanks (S n) n (D.x n) (D.T₀ n) (D.T₁ n) (E n) := by
    have hx := D.period.tendsto.eventually (lt_mem_nhds D.period.pos)
    filter_upwards [D.period.mem, hx, D.budgets, hP.omits, h60] with n hS hpos hb hnot hn
    have hp : 0 < D.x n := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_div] at hpos
      exact (lt_irrefl 0) hpos
    have h2 := even_iff_two_dvd.mpr ((by decide : 2 ∣ 60).trans hn)
    exact Classical.epsilon_spec (exists_lowerMixedRanks hnot hS hp h2 hb.2.2.2.1)
  have hleft : Tendsto (fun n => 2 * (((rowResidues (S n) (D.x n) (D.T₀ n)).card : ℝ) / n) +
      ((rowResidues (S n) (D.x n) (D.T₁ n)).card : ℝ) / n) U (𝓝 (2 * v₀ + v₁)) :=
    (D.mass₀.const_mul 2).add D.mass₁
  rcases mixed_const_or_tendsto U E with ⟨e, heEq⟩ | hGrow
  · have hFixed : ∀ᶠ n in U, LowerMixedRanks (S n) n (D.x n) (D.T₀ n) (D.T₁ n) e := by
      filter_upwards [hE, heEq] with n hn he
      simpa only [he] using hn
    obtain ⟨n, hn, hn60⟩ := (hFixed.and h60).exists
    have he := hn.2.1
    have hno : ¬ e ∣ 60 := fun h => hn.2.2.1 (h.trans hn60)
    have hseven := seven_le_of_not_dvd_sixty he hno
    have hex : ∀ᶠ n in U, e ∣ D.x n := hFixed.mono fun _ h => h.1
    let _ : NeZero e := ⟨he.ne'⟩
    by_cases heLarge : 28 ≤ e
    · have hM : 2 * v₀ + v₁ ≤ (1 + 1 / (e : ℝ)) * a := by
        apply le_of_tendsto_of_tendsto hleft (D.period.tendsto.const_mul _)
        exact hFixed.mono fun n h => lowerMixed_large_phase h
      have h28 : (28 : ℝ) ≤ e := Nat.cast_le.mpr heLarge
      have hcomp : 1 / (e : ℝ) ≤ 1 / 28 := div_le_div_of_nonneg_left zero_le_one (by norm_num) h28
      have hm := mul_le_mul_of_nonneg_right (add_le_add_left hcomp 1) ha
      refine ⟨by linarith only [hm, hM, hFour], ?_⟩
      intro h₉ hv₁
      have htop : v₀ + v₁ ≤ (9 / 14) * a := by linarith only [hm, hM, hv₁]
      let k := (e + 1) / 3
      have hB : ∀ᶠ n in U, (mixedLabels (S n) (D.x n) (D.T₂ n) e).card ≤ k := by
        filter_upwards [hFixed] with n hn
        obtain ⟨_, _, _, _, hK, _, _⟩ := hn
        have hnest := Finset.card_le_card (mixedLabels_mono (S n) (D.x n) e (D.nested n).2.2)
        apply (Finset.card_le_card (mixedLabels_mono (S n) (D.x n) e (D.nested n).2.1)).trans
        apply (Nat.le_div_iff_mul_le (by decide)).mpr
        omega
      have hRate : (k : ℝ) / e ≤ 29 / 84 := by
        have hk : 3 * k ≤ e + 1 := by dsimp [k]; omega
        have hkR : (3 : ℝ) * k ≤ (e : ℝ) + 1 := by exact_mod_cast hk
        apply rate_le he
        linarith only [hkR, h28]
      have hb := (D.bottom_le_of_card hP he hex hB).trans
        (mul_le_mul_of_nonneg_right hRate (le_max_left _ _))
      rw [hrEq] at hb
      exact lowerMedium_largeMixed hs₀ hs₁ h₉ ha₁ htop hb
    · obtain ⟨k₀, hk₀⟩ := forall_card_const (S := S) (U := U) D.x D.T₀ e
      obtain ⟨k₁, hk₁⟩ := forall_card_const (S := S) (U := U) D.x D.T₁ e
      obtain ⟨n, hR, h₀, h₁, hn60⟩ := ((hFixed.and (hk₀.and (hk₁.and h60)))).exists
      obtain ⟨_, _, _, hhalf, hK, _, _⟩ := hR
      rw [h₀] at hhalf hK
      rw [h₁] at hK
      have hx := D.period.tendsto.eventually (lt_mem_nhds D.period.pos)
      obtain ⟨n', hx', hc₀, hc₁⟩ := (hx.and (hk₀.and hk₁)).exists
      have hxn : 0 < D.x n' := by
        by_contra! h
        rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_div] at hx'
        exact (lt_irrefl 0) hx'
      have hkpos₀ : 1 ≤ k₀ := by
        rw [← hc₀]
        exact Finset.card_pos.mpr ⟨0, zero_mem_windowLabels _ _ _ _ hxn⟩
      have hkpos₁ : 1 ≤ k₁ := by
        rw [← hc₁]
        exact Finset.card_pos.mpr ⟨0, zero_mem_windowLabels _ _ _ _ hxn⟩
      have hnest : k₁ ≤ k₀ := by
        rw [← h₀, ← h₁]
        exact Finset.card_le_card (mixedLabels_mono _ _ _ (D.nested n).2.2)
      have hcert := mixed_covered hseven (by omega) hno hkpos₀ hkpos₁ hnest hhalf hK
      have hV₀ : v₀ ≤ ((top e k₀).val : ℝ) * a := by
        rw [top_val hkpos₀]
        cases hhit : tripleHitOK e k₀
        · simp only [Bool.false_eq_true, ite_false, sub_zero]
          apply le_of_tendsto_of_tendsto D.mass₀ (D.period.tendsto.const_mul _)
          filter_upwards [hFixed, hk₀] with n hF hc
          have h := phase_le_of_card (n := n) he hF.2.2.2.2.2.1
          simpa only [hc] using h
        · apply D.top_charge hP ha₀ hτmax he hex hk₀
          filter_upwards [h60, hx, hk₀] with n hn hp hc
          have hpos : 0 < D.x n := by
            by_contra! h
            rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_div] at hp
            exact (lt_irrefl 0) hp
          apply kneser_triple_hit he _ (zero_mem_windowLabels _ _ _ _ hpos)
          intro d hde hd
          rw [hc]
          exact tripleHit_sound he hhit hde (fun h => hd (h.trans hn))
      have hV₁ : v₁ ≤ (k₁ : ℝ) / e * a := by
        apply le_of_tendsto_of_tendsto D.mass₁ (D.period.tendsto.const_mul _)
        filter_upwards [hFixed, hk₁] with n hF hc
        have h := phase_le_of_card (n := n) he hF.2.2.2.2.2.2
        simpa only [hc] using h
      have hV₂ : v₂ ≤ (k₁ : ℝ) / e * max 0 (s - 3 * a) := by
        rw [← hrEq]
        apply D.bottom_le_of_card hP he hex
        filter_upwards [hk₁] with n hc
        rw [← hc]
        exact Finset.card_le_card (mixedLabels_mono _ _ _ (D.nested n).2.1)
      refine ⟨?_, ?_⟩
      · have hm := mul_le_mul_of_nonneg_right (mixed_low_sound he hcert) ha
        have hmid : v₁ ≤ min ((k₁ : ℝ) / e) (2 / 7) * a := by
          rw [min_mul_of_nonneg _ _ ha]
          exact le_min hV₁ hFour
        linarith only [hV₀, hmid, hm]
      · intro h₉ hv₁
        have hm := mixed_high_sound he hcert h₉ ha₁ hs₀ hs₁
        have hmid : v₁ ≤ min ((k₁ : ℝ) / e) (1 / 4) * a := by
          rw [min_mul_of_nonneg _ _ ha]
          exact le_min hV₁ (by linarith only [hv₁])
        linarith only [hV₀, hmid, hV₂, hm]
  · have hr := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hGrow
    have hlim : Tendsto (fun n => (1 + 1 / (E n : ℝ)) * ((D.x n : ℝ) / n)) U (𝓝 a) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hr).mul D.period.tendsto
    have hM : 2 * v₀ + v₁ ≤ a :=
      le_of_tendsto_of_tendsto hleft hlim (hE.mono fun n hn => lowerMixed_large_phase hn)
    refine ⟨by linarith only [hM, hFour, ha], ?_⟩
    intro h₉ hv₁
    have hbottom : P (τ - 3 * a) = 0 :=
      Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _
        (by linarith only [hτmax, ha₀])
    have hv₂ : v₂ ≤ 1 / 8 - a := by
      change P (τ - 2 * a) - P (τ - 2 * a - a) ≤ _
      rw [show τ - 2 * a - a = τ - 3 * a by linarith, hbottom, sub_zero]
      exact lowerBottom_cap hP h60 ha₁ (by rw [hτ]; linarith [le_max_right s (3 * a)])
        (by linarith only [hτmax])
    linarith only [hM, hv₁, hv₂, h₉, hs₀]


/-- The outer pair of a short top and its clipped bottom has at most half the
period. At an odd saturated quotient the bottom progression width and the
three-slot top charge pay for the possible extra half label. -/
theorem LowerCutoffs.outer_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a τ : ℝ} (hP : StandingProfile U S P a) (D : LowerCutoffs U S P a τ)
    (h60 : ∀ᶠ n in U, 60 ∣ n) (ha : 1 / 10 ≤ a) (hτ : τ ≤ 3 / 8) :
    windowMass P a τ + windowMass P a (τ - 2 * a) ≤ a / 2 := by
  classical
  let v₀ := windowMass P a τ
  let v₂ := windowMass P a (τ - 2 * a)
  change v₀ + v₂ ≤ _
  have haR : 0 ≤ a := by linarith only [ha]
  have hWidth : max 0 (τ - 3 * a) ≤ (3 / 4) * a := by
    apply max_le <;> linarith only [ha, hτ]
  let G (n : ℕ) := Classical.epsilon (LowerOuterRanks (S n) n (D.x n) (D.T₀ n) (D.T₂ n))
  have hx := D.period.tendsto.eventually (lt_mem_nhds D.period.pos)
  have hG : ∀ᶠ n in U, LowerOuterRanks (S n) n (D.x n) (D.T₀ n) (D.T₂ n) (G n) := by
    filter_upwards [D.period.mem, hx, D.budgets, hP.omits, h60] with n hS hpos hb hnot hn
    have hp : 0 < D.x n := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_div] at hpos
      exact (lt_irrefl 0) hpos
    exact Classical.epsilon_spec (exists_lowerOuterRanks hnot hS hp ((by decide : 2 ∣ 60).trans hn)
      hb.2.2.2.2)
  rcases mixed_const_or_tendsto U G with ⟨e, heq⟩ | hGrow
  · have hFixed : ∀ᶠ n in U, LowerOuterRanks (S n) n (D.x n) (D.T₀ n) (D.T₂ n) e := by
      filter_upwards [hG, heq] with n hn he
      simpa only [he] using hn
    obtain ⟨n, hn⟩ := hFixed.exists
    have he := hn.2.1
    have heR : (0 : ℝ) < e := Nat.cast_pos.mpr he
    let _ : NeZero e := ⟨he.ne'⟩
    obtain ⟨k₀, hk₀⟩ := forall_card_const (S := S) (U := U) D.x D.T₀ e
    obtain ⟨k₂, hk₂⟩ := forall_card_const (S := S) (U := U) D.x D.T₂ e
    obtain ⟨n, hn, h₀, h₂, hnpos⟩ := (hFixed.and (hk₀.and (hk₂.and hx))).exists
    obtain ⟨_, _, _, hHalf, hEven, _, _⟩ := hn
    rw [h₀, h₂] at hHalf hEven
    have hV₀ : v₀ ≤ (k₀ : ℝ) / e * a := by
      apply le_of_tendsto_of_tendsto D.mass₀ (D.period.tendsto.const_mul _)
      filter_upwards [hFixed, hk₀] with n hn hc
      have h := phase_le_of_card (n := n) he hn.2.2.2.2.2.1
      simpa only [hc] using h
    by_cases hExact : 2 * (k₀ + k₂) ≤ e
    · have hV₂ : v₂ ≤ (k₂ : ℝ) / e * a := by
        apply le_of_tendsto_of_tendsto D.mass₂ (D.period.tendsto.const_mul _)
        filter_upwards [hFixed, hk₂] with n hn hc
        have h := phase_le_of_card (n := n) he hn.2.2.2.2.2.2
        simpa only [hc] using h
      have hNat : 2 * ((k₀ : ℝ) + k₂) ≤ e := by exact_mod_cast hExact
      have hRate : (k₀ : ℝ) / e + (k₂ : ℝ) / e ≤ 1 / 2 := by
        rw [← add_div, div_le_iff₀ heR]
        linarith only [hNat]
      have hmul := mul_le_mul_of_nonneg_right hRate haR
      linarith only [hV₀, hV₂, hmul]
    · have hodd : Odd e := by
        rcases Nat.even_or_odd e with hev | hodd
        · exact (hExact (hEven hev)).elim
        · exact hodd
      have hFull : 2 * (k₀ + k₂) = e + 1 := by omega
      have hFullR : 2 * ((k₀ : ℝ) + k₂) = (e : ℝ) + 1 := by exact_mod_cast hFull
      have hwidth := D.bottom_le_of_card hP he (hFixed.mono fun _ h => h.1)
        (hk₂.mono fun _ h => h.le)
      have hV₂ := hwidth.trans (mul_le_mul_of_nonneg_left hWidth
        (show 0 ≤ (k₂ : ℝ) / e by positivity))
      by_cases hk : 2 ≤ k₂
      · have hkR : (2 : ℝ) ≤ k₂ := Nat.cast_le.mpr hk
        have hRate : (k₀ : ℝ) / e + (3 / 4) * ((k₂ : ℝ) / e) ≤ 1 / 2 := by
          rw [← mul_div_assoc, ← add_div, div_le_iff₀ heR]
          linarith only [hFullR, hkR]
        have hmul := mul_le_mul_of_nonneg_right hRate haR
        linarith only [hV₀, hV₂, hmul]
      · have hpos : 0 < D.x n := by
          by_contra! h
          rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_div] at hnpos
          exact (lt_irrefl 0) hnpos
        have hkPos : 1 ≤ k₂ := by
          rw [← h₂]
          exact Finset.card_pos.mpr ⟨0, zero_mem_windowLabels _ _ _ _ hpos⟩
        have hkOne : k₂ = 1 := by omega
        have hHit : ∀ᶠ n : ℕ in U, (n : ZMod e) ∈
            mixedLabels (S n) (D.x n) (D.T₀ n) e + mixedLabels (S n) (D.x n) (D.T₀ n) e +
              mixedLabels (S n) (D.x n) (D.T₀ n) e := by
          filter_upwards [hx, hk₀, h60] with n hpos hc hn
          have hp : 0 < D.x n := by
            by_contra! h
            rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_div] at hpos
            exact (lt_irrefl 0) hpos
          apply triple_hits_of_half_support he hodd hn _ (zero_mem_windowLabels _ _ _ _ hp)
          rw [hc]
          omega
        have hv₀ := D.top_charge hP ha hτ he (hFixed.mono fun _ h => h.1) hk₀ hHit
        have hRate : ((k₀ : ℝ) - 5 / 12) / e + (3 / 4) * ((k₂ : ℝ) / e) ≤ 1 / 2 := by
          rw [← mul_div_assoc, ← add_div, div_le_iff₀ heR]
          norm_num [hkOne] at hFullR ⊢
          linarith only [hFullR]
        have hmul := mul_le_mul_of_nonneg_right hRate haR
        linarith only [hv₀, hV₂, hmul]
  · have hr := (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)).comp hGrow
    have hRight : Tendsto (fun n => ((1 / 2 : ℝ) + (1 / 2 : ℝ) / G n) * ((D.x n : ℝ) / n))
        U (𝓝 (a / 2)) := by
      convert ((tendsto_const_nhds (x := (1 / 2 : ℝ))).add hr).mul D.period.tendsto using 1 <;>
        simp [div_eq_mul_inv, mul_comm]
    apply le_of_tendsto_of_tendsto (D.mass₀.add D.mass₂) hRight
    filter_upwards [hG] with n hn
    obtain ⟨_, he, _, hhalf, _, h₀, h₂⟩ := hn
    let k₀ := (mixedLabels (S n) (D.x n) (D.T₀ n) (G n)).card
    let k₂ := (mixedLabels (S n) (D.x n) (D.T₂ n) (G n)).card
    have heR : (0 : ℝ) < G n := Nat.cast_pos.mpr he
    have hR : 2 * ((k₀ : ℝ) + k₂) ≤ (G n : ℝ) + 1 := by exact_mod_cast hhalf
    have hRate : (k₀ : ℝ) / G n + (k₂ : ℝ) / G n ≤ (1 / 2 : ℝ) + (1 / 2 : ℝ) / G n := by
      rw [← add_div, div_le_iff₀ heR, add_mul, div_mul_cancel₀ _ heR.ne']
      linarith only [hR]
    have h₀' := phase_le_of_card (n := n) he h₀
    have h₂' := phase_le_of_card (n := n) he h₂
    have hm := mul_le_mul_of_nonneg_right hRate (show (0 : ℝ) ≤ (D.x n : ℝ) / n by positivity)
    change (((rowResidues (S n) (D.x n) (D.T₀ n)).card : ℝ) / n) +
      ((rowResidues (S n) (D.x n) (D.T₂ n)).card : ℝ) / n ≤ _
    linarith only [h₀', h₂', hm]

end Erdos361.Row17
